import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMatrixJets47

-- Source unit FourthMatrixLoss47.lean
section UnitOfFourthMatrixLoss47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

private theorem mix_dvd {D L A B : K[X]} (a : D∣A*L) (b : D∣B*L) :
    D∣EuclideanDomain.gcd A B*L := by
  rw [EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm A,mul_right_comm B]
  exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _)
theorem charge (i : Fin 2) (n : s.T i≠0) (L : K[X]) (h : s.D∣f.H*L)
    (d : s.D∣s.D.derivative^2*L) (bound : L.natDegree+221706≤ s.D.natDegree) : L=0 := by
  let G := EuclideanDomain.gcd f.H (EuclideanDomain.gcd s.D (s.D.derivative^2))
  have g : s.D∣G*L := mix_dvd h (mix_dvd (dvd_mul_right _ _) d)
  have gs : Squarefree G := f.hs.squarefree_of_dvd (EuclideanDomain.gcd_dvd_left _ _)
  have ge : G∣EuclideanDomain.gcd s.D (s.D.derivative^2) := EuclideanDomain.gcd_dvd_right _ _
  have gD : G∣s.D := ge.trans (EuclideanDomain.gcd_dvd_left _ _)
  have gd : G∣s.D.derivative := (gs.dvd_pow_iff_dvd (by decide : 2≠0)).mp
      (ge.trans (EuclideanDomain.gcd_dvd_right _ _))
  have gt : G∣s.T i := by
    rw [T,derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_left gd _) (dvd_mul_of_dvd_left gD _)
  obtain ⟨r,e⟩ := (derivative_eq_zero_iff_sq _).mp (s.T_flat i)
  have gr : G∣r := (gs.dvd_pow_iff_dvd (by decide : 2≠0)).mp (e ▸ gt)
  have rn : r≠0 := by intro b; rw [e,b,zero_pow (by decide : 2≠0)] at n;exact n rfl
  by_contra ln
  have b := natDegree_le_of_dvd (g.trans (mul_dvd_mul_right gr L)) (mul_ne_zero rn ln)
  rw [natDegree_mul rn ln] at b
  have t := s.T_deg i n
  rw [e,natDegree_pow] at t
  have := s.dd
  omega

end Span47
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixLoss47

-- Source unit FourthMatrixRaw47.lean
section UnitOfFourthMatrixRaw47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

private theorem raw_single {a b D u v X₃ : K[X]}
    (e : X₃=(D*u).derivative) (d : D∣a*v+b*u) :
    D∣b*X₃+a*D.derivative*v := by
  obtain ⟨r,h⟩ := d
  refine ⟨b*u.derivative+D.derivative*r,?_⟩
  rw [e,derivative_mul]
  linear_combination D.derivative*h
private theorem raw_move {D L r R a A H u v : K[X]} (k : K[X])
    (cop : IsCoprime D (r*R))
    (h : H*u^2+D*v=0)
    (d : D∣L*(r*R)+a*A*D.derivative*v)
    (m : D∣k*u^2) :
    D∣k*L := by
  have E := congrArg derivative h
  rw [derivative_add,derivative_mul,derivative_square,mul_zero,add_zero,derivative_mul,
       derivative_zero] at E
  obtain ⟨x,xe⟩ := d
  obtain ⟨y,ye⟩ := m
  apply cop.dvd_of_dvd_mul_right
  refine ⟨k*x+k*a*A*v.derivative+a*A*H.derivative*y,?_⟩
  linear_combination k*xe - k*a*A*E + a*A*H.derivative*ye

theorem raw_pair {a b A B D H u v U V X₁ X₂ r R : K[X]}
    (eu : X₁=(D*u).derivative) (eU : X₂=(D*U).derivative)
    (du : D∣a*v+b*u) (dU : D∣A*V+B*U)
    (t : X₁*R=X₂*r)
    (w : (H*u^2+D*v)*R^2=(H*U^2+D*V)*r^2)
    (cr : IsCoprime D r) (cR : IsCoprime D R) :
    D∣H*(b*A*X₂+B*a*X₁) ∧ D∣D.derivative^2*(b*A*X₂+B*a*X₁) := by
  let L := b*A*X₂+B*a*X₁
  let x := u*R+U*r
  let y := v*R^2+V*r^2
  have h : H*x^2+D*y=0 := by
    unfold x y
    rw [add_pow_char _ _ 2]
    linear_combination w+(H*U^2+D*V)*r^2*CharTwo.two_eq_zero (R:=K[X])
  have d : D∣L*(r*R)+a*A*D.derivative*y := by
    obtain ⟨l,e⟩ := raw_single eu du
    obtain ⟨m,e'⟩ := raw_single eU dU
    refine ⟨A*R^2*l+a*r^2*m,?_⟩
    unfold L y
    linear_combination A*R^2*e+a*r^2*e'+(B*a*r-b*A*R)*t
  have hx : D∣H*x^2 := ⟨-y, by linear_combination h⟩
  have tx : D∣D.derivative*x := by
    refine ⟨-(u.derivative*R+U.derivative*r),?_⟩
    rw [eu,eU,derivative_mul,derivative_mul] at t
    unfold x
    linear_combination t + (D.derivative*U+D*U.derivative)*r*CharTwo.two_eq_zero (R:=K[X])
  have dx : D∣D.derivative^2*x^2 := by
    rw [←mul_pow]
    exact dvd_pow tx (by decide)
  exact ⟨raw_move H (cr.mul_right cR) h d hx,raw_move _ (cr.mul_right cR) h d dx⟩

end Span47
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixRaw47

-- Source unit FourthMatrixFilter47.lean
section UnitOfFourthMatrixFilter47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

theorem split_pair {A B : K[X]} (n : A≠0 ∨ B≠0) :
    ∃ g r t : K[X], g≠0 ∧ IsCoprime r t ∧ A=g*r ∧ B=g*t := by
  let g := EuclideanDomain.gcd A B
  have ga : g∣A := EuclideanDomain.gcd_dvd_left _ _
  have gb : g∣B := EuclideanDomain.gcd_dvd_right _ _
  have gn : g≠0 := by
    intro e
    rw [e,zero_dvd_iff] at ga gb
    exact n.elim (fun h => h ga) (fun h => h gb)
  obtain ⟨r,re⟩ := ga
  obtain ⟨t,te⟩ := gb
  refine ⟨g,r,t,gn,?_,re,te⟩
  refine ⟨EuclideanDomain.gcdA A B,EuclideanDomain.gcdB A B,?_⟩
  apply mul_left_cancel₀ gn
  have h : g=A*EuclideanDomain.gcdA A B+B*EuclideanDomain.gcdB A B :=
    EuclideanDomain.gcd_eq_gcd_ab _ _
  calc
    _ = g*r*EuclideanDomain.gcdA A B+g*t*EuclideanDomain.gcdB A B := by ring
    _ = _ := by rw [←re,←te,←h,mul_one]

theorem coprime_labels {r t : K[X]} (cop : IsCoprime r t)
    {x y : K[X]} (h : IsUnit (x-y)) : IsCoprime (r+x*t) (r+y*t) := by
  let g := EuclideanDomain.gcd (r+x*t) (r+y*t)
  have ga : g∣r+x*t := EuclideanDomain.gcd_dvd_left _ _
  have gb : g∣r+y*t := EuclideanDomain.gcd_dvd_right _ _
  have gt : g∣t := by
    have d : g∣(x-y)*t := by
      rw [show (x-y)*t=(r+x*t)-(r+y*t) by ring]
      exact dvd_sub ga gb
    exact d.trans (by
      obtain ⟨a,e⟩ := h.exists_right_inv
      exact ⟨a, by rw [mul_right_comm,e,one_mul]⟩)
  have gr : g∣r := by
    simpa only [add_sub_cancel_right] using dvd_sub ga (dvd_mul_of_dvd_right gt x)
  exact EuclideanDomain.gcd_isUnit_iff.mp (cop.isUnit_of_dvd' gr gt)

theorem good_labels {D r t : K[X]} (dn : D≠0) (cop : IsCoprime r t)
    (hq : q=1∨q=2) (S : Finset K) :
    ∃ U⊆S, S.card≤ U.card+D.natDegree ∧ ∀ z∈U, IsCoprime D (r+zc47 q z*t) := by
  classical
  let F : K→ K[X] := fun z => r+zc47 q z*t
  let G : K→ K[X] := fun z => EuclideanDomain.gcd D (F z)
  let E := S.filter fun z => ¬IsCoprime D (F z)
  have gD (z : K) : G z ∣ D := EuclideanDomain.gcd_dvd_left _ _
  have gF (z : K) : G z ∣ F z := EuclideanDomain.gcd_dvd_right _ _
  have nz (z : K) : G z≠0 := by
    intro e
    have := gD z
    rw [e] at this
    exact dn (zero_dvd_iff.mp this)
  have pos (z : K) (hz : z∈E) : 1≤(G z).natDegree := by
    by_contra! h
    apply (Finset.mem_filter.mp hz).2
    apply EuclideanDomain.gcd_isUnit_iff.mp
    change IsUnit (G z)
    apply isUnit_iff_degree_eq_zero.mpr
    rw [degree_eq_natDegree (nz z),show (G z).natDegree=0 by omega]
    rfl
  have dvd : (∏ z∈E,G z) ∣ D := by
    apply Finset.prod_dvd_of_coprime _ (fun z _ => gD z)
    intro z _ y _ h
    exact IsCoprime.mono (gF z) (gF y) (coprime_labels cop (zc47_unit hq h))
  have cap := natDegree_le_of_dvd dvd dn
  rw [natDegree_prod _ _ (fun z _ => nz z)] at cap
  have size := (Finset.sum_le_sum pos).trans cap
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at size
  refine ⟨S\E,Finset.sdiff_subset,?_,?_⟩
  · exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _) size)
  intro z hz
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hz
  exact by_contra fun h => b (Finset.mem_filter.mpr ⟨a,h⟩)

end Span47
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixFilter47

-- Source unit FourthMatrixPair47.lean
section UnitOfFourthMatrixPair47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

def tz (z : K) := part s.T (zc47 q z)
def wz (z : K) := part s.W (zc47 q z ^2)
def uz (z : K) := part s.u (zc47 q z)
def vz (z : K) := part s.v (zc47 q z ^2)
theorem tz_eq (z : K) : s.tz z=(s.D*s.uz z).derivative := by
  rw [tz,uz,part,part,T,T,mul_add,mul_left_comm s.D (zc47 q z),
    derivative_add,derivative_mul (f:=zc47 q z),zc47,derivative_square,zero_mul,zero_add]
theorem wz_eq (z : K) : s.wz z=f.H*(s.uz z)^2+s.D*s.vz z := by
  rw [wz,uz,vz,part,part,part,W,W,add_pow_char _ _ 2]
  ring
theorem vz_dvd (z : K) (hz : z∈S) :
    s.D∣f.a z*s.vz z+f.b z*s.uz z := by
  rw [vz,uz,zc47,←pow_mul]
  exact (s.eq_row z hz).2
theorem wz_pair (z y : K) : s.wz z*(s.tz y)^2=s.wz y*(s.tz z)^2 := by
  unfold wz tz part
  rw [add_pow_char _ _ 2,add_pow_char _ _ 2]
  linear_combination ((zc47 q y)^2-(zc47 q z)^2)*s.W_pair 0 1

theorem tz_degree (i : Fin 2) (n : s.T i≠0) (z : K) :
    (s.tz z).natDegree+837706≤ s.D.natDegree := by
  have t := s.T_deg i n
  have d (k : Fin 2) : (s.T k).natDegree≤ s.D.natDegree-837706 := by
    by_cases h : s.T k=0
    · simp [h]
    have := s.T_deg k h
    omega
  have h : (s.tz z).natDegree≤ s.D.natDegree-837706 := part_deg d (z^q) 2
  omega

theorem pair_linear (i : Fin 2) (n : s.T i≠0)
    (z y : K) (hz : z∈S) (hy : y∈S) {g r R : K[X]}
    (gn : g≠0) (tr : s.tz z=g*r) (tR : s.tz y=g*R)
    (cr : IsCoprime s.D r) (cR : IsCoprime s.D R) :
    f.b z*f.a y*s.tz y=f.b y*f.a z*s.tz z := by
  have wt : (f.H*(s.uz z)^2+s.D*s.vz z)*R^2=(f.H*(s.uz y)^2+s.D*s.vz y)*r^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 gn)
    rw [←s.wz_eq,←s.wz_eq,mul_assoc,mul_assoc,mul_comm (R^2),mul_comm (r^2),
        ←mul_pow,←mul_pow,←tr,←tR]
    exact s.wz_pair z y
  have p := raw_pair (s.tz_eq z) (s.tz_eq y) (s.vz_dvd z hz) (s.vz_dvd y hy)
    (show s.tz z*R=s.tz y*r by rw [tr,tR];ring) wt cr cR
  have cap : (f.b z*f.a y*s.tz y+f.b y*f.a z*s.tz z).natDegree+221706≤ s.D.natDegree := by
    have d (a b : K) (ha : a∈S) (hb : b∈S) :
        (f.b a*f.a b*s.tz b).natDegree+221706≤ s.D.natDegree := by
      have m := natDegree_mul_le.trans (Nat.add_le_add
          (natDegree_mul_le.trans (Nat.add_le_add (f.bd _ ha) (f.ad _ hb)))
          (le_refl (s.tz b).natDegree))
      have := s.tz_degree i n b
      omega
    have u := d z y hz hy
    have v := d y z hy hz
    have b := natDegree_add_le (f.b z*f.a y*s.tz y) (f.b y*f.a z*s.tz z)
    omega
  exact (eq_neg_of_add_eq_zero_left (s.charge i n _ p.1 p.2 cap)).trans (CharTwo.neg_eq _)

end Span47
end

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixPair47

-- Source unit FourthMatrixLinear47.lean
section UnitOfFourthMatrixLinear47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

def restrict {U : Finset K} (sub : U⊆S) : Family47 U q :=
  ⟨f.a,f.b,f.c,f.H,f.Y0,f.Y1,f.hn,f.hd,f.hu,f.hs,
    fun z hz => f.an z (sub hz),fun z hz => f.ad z (sub hz),
    fun z hz => f.bd z (sub hz),fun z hz => f.cd z (sub hz),
    fun z hz => f.fit z (sub hz),fun z hz => f.noRoot z (sub hz)⟩

namespace Span47
variable {f} (s : f.Span47)
theorem linear_restrict (hq : q=1∨q=2) (hs : 1232004≤ S.card)
    (i : Fin 2) (n : s.T i≠0) :
    ∃ U : Finset K, ∃ sub : U⊆S, S.card≤ U.card+1232000 ∧ (f.restrict sub).Linear := by
  have someT : s.T 0≠0 ∨ s.T 1≠0 := by
    fin_cases i
    · exact Or.inl n
    · exact Or.inr n
  obtain ⟨g,r,t,gn,cop,e,e'⟩ := split_pair someT
  have tr (z : K) : s.tz z=g*(r+zc47 q z*t) := by
    rw [tz,part,e,e'];ring
  obtain ⟨U,sub,large,cr⟩ := good_labels s.dn cop hq S
  have hd := s.dd
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by omega : 0< U.card)
  have yn : s.tz y≠0 := by
    rw [tr]
    apply mul_ne_zero gn
    intro h
    have d := cr y hy
    rw [h] at d
    have a := d.isUnit_of_dvd (dvd_zero _)
    have b := natDegree_le_of_dvd (a.dvd : s.D∣(1 : K[X])) one_ne_zero
    rw [natDegree_one] at b
    have := s.T_deg i n
    omega
  refine ⟨U,sub,by omega,f.b y*s.T 0,f.b y*s.T 1,f.a y*s.tz y,
    mul_ne_zero (f.an _ (sub hy)) yn,?_⟩
  intro z hz
  change f.a z*(f.b y*s.T 0+zc47 q z*(f.b y*s.T 1))=f.b z*(f.a y*s.tz y)
  have w := s.pair_linear i n z y (sub hz) (sub hy) gn (tr z) (tr y) (cr z hz) (cr y hy)
  unfold tz part at w
  rw [tz,part]
  linear_combination -w

end Span47

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixLinear47

-- Source unit FourthMatrixRich47.lean
section UnitOfFourthMatrixRich47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable def msg (z : K) := f.Y0+C (z^q)*f.Y1
structure Rich where
  l : K[X]
  hl : f.H*l=Ndom
  ld : l.natDegree≤9150
  P : K → K[X]
  J : K → K[X]
  pd : ∀ z∈S, (P z).natDegree≤1048575
  jd : ∀ z∈S, f.H.natDegree≤(J z).natDegree+618171
  jh : ∀ z∈S, J z∣f.H
  jy : ∀ z∈S, J z∣P z+f.msg z
  fp : ∀ z∈S, J z^3∣f.a z*(P z)^4+f.H*f.b z*(P z)^2+f.c z
  fn : ∀ z∈S, f.a z*(P z)^4+f.H*f.b z*(P z)^2+f.c z≠0
  M0 : K → K[X]
  M1 : K → K[X]
  M2 : K → K[X]
  md0 : ∀ z∈S, (M0 z).natDegree≤5550874
  md1 : ∀ z∈S, (M1 z).natDegree≤3453724
  md2 : ∀ z∈S, (M2 z).natDegree≤1356574
  flat0 : ∀ z∈S, (M0 z).derivative=0
  flat1 : ∀ z∈S, (M1 z).derivative=0
  flat2 : ∀ z∈S, (M2 z).derivative=0
  m1 : ∀ z∈S, f.H^2∣M1 z+(f.H*f.b z*f.msg z).derivative
  m0 : ∀ z∈S, f.H^4∣M0 z+M1 z*(f.msg z)^2+M2 z*(f.msg z)^4+
      ((f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2+f.c z)*f.msg z).derivative

def Rich.restrict {f : Family47 S q} (r : f.Rich) {U : Finset K} (sub : U⊆S) :
    (f.restrict sub).Rich :=
  ⟨r.l,r.hl,r.ld,r.P,r.J,fun z hz => r.pd z (sub hz),fun z hz => r.jd z (sub hz),
   fun z hz => r.jh z (sub hz),fun z hz => r.jy z (sub hz),fun z hz => r.fp z (sub hz),
   fun z hz => r.fn z (sub hz),r.M0,r.M1,r.M2,fun z hz => r.md0 z (sub hz),
   fun z hz => r.md1 z (sub hz),fun z hz => r.md2 z (sub hz),
   fun z hz => r.flat0 z (sub hz),fun z hz => r.flat1 z (sub hz),
   fun z hz => r.flat2 z (sub hz),fun z hz => r.m1 z (sub hz),fun z hz => r.m0 z (sub hz)⟩

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixRich47

-- Source unit FourthMatrixJetLift47.lean
section UnitOfFourthMatrixJetLift47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

private theorem deriv_dvd47 {x p : K[X]} (f : x.derivative=0) (h : x∣p) : x∣p.derivative := by
  obtain ⟨r,e⟩ := h
  rw [e,derivative_mul,f,zero_mul,zero_add]
  exact dvd_mul_right _ _

theorem lift47 {x y Yp a b c p0 p1 p2 : K[X]} (dy : x∣Yp-y)
   (base : x^3∣a*y^4+b*y^2+c) (mid : x∣b)
   (small : x^2∣p1+(b*y).derivative)
   (big : x^4∣p0+p1*y^2+p2*y^4+((a*y^4+b*y^2+c)*y).derivative) :
    x^3∣c+a*Yp^4+b*Yp^2 ∧ x^2∣p1+(b*Yp).derivative ∧
    x^4∣p0+p1*Yp^2+p2*Yp^4+((a*Yp^4+b*Yp^2+c)*Yp).derivative := by
  let w := Yp-y
  have ep : Yp=y+w := by unfold w;ring
  have x2 : x^2∣w^2 := pow_dvd_pow_of_dvd dy _
  have x4 : x^4∣w^4 := pow_dvd_pow_of_dvd dy _
  have b2 : x^2∣(b*w).derivative :=
    deriv_dvd47 (derivative_square _) (by rw [sq]; exact mul_dvd_mul mid dy)
  have ex : a*Yp^4+b*Yp^2+c=a*y^4+b*y^2+c+a*w^4+b*w^2 := by
    rw [ep,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
    ring
  refine ⟨?_,?_,?_⟩
  · rw [show c+a*Yp^4+b*Yp^2=a*Yp^4+b*Yp^2+c by ring,ex]
    exact dvd_add (dvd_add base (dvd_mul_of_dvd_right
       ((pow_dvd_pow x (by decide : 3≤4)).trans x4) _)) (by rw [pow_succ' x 2];exact mul_dvd_mul mid x2)
  · rw [ep,mul_add,derivative_add,←add_assoc]
    exact dvd_add small b2
  have xw : x^4∣((a*y^4+b*y^2+c)*w).derivative :=
    deriv_dvd47 (derivative_fourth _) (by rw [pow_succ x 3]; exact mul_dvd_mul base dy)
  have xP : x^4∣(p2+(a*Yp).derivative)*w^4 := dvd_mul_of_dvd_right x4 _
  have xs : x^4∣(p1+(b*y).derivative+(b*w).derivative)*w^2 := by
    rw [show (4:ℕ)=2+2 from rfl,pow_add]
    exact mul_dvd_mul (dvd_add small b2) x2
  have h := dvd_add (dvd_add (dvd_add big xw) xP) xs
  convert h using 1
  rw [ex,ep,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  rw [show (2:ℕ)^2=4 from rfl]
  simp only [derivative_add,derivative_mul,derivative_square,derivative_fourth,
    zero_mul,mul_zero,zero_add,add_zero]
  ring

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixJetLift47

-- Source unit FourthMatrixJetNative47.lean
section UnitOfFourthMatrixJetNative47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable def Mi (D : KerD45Data) (i : Fin 3) := (D.Pj i).comp (X^2)
theorem jet_at47 (D : KerD45Data) (i : I) (hi : 2≤ D.k i) (Yp : K[X])
   (ey : Yp.eval (BinaryIRSProfile.domain i)=D.y i) :
    (X-C (BinaryIRSProfile.domain i))^3∣D.gj 0+D.gj 2*Yp^4+D.gj 1*Yp^2 ∧
    (X-C (BinaryIRSProfile.domain i))^2∣Mi D 1+(D.gj 1*Yp).derivative ∧
    (X-C (BinaryIRSProfile.domain i))^4∣Mi D 0+Mi D 1*Yp^2+Mi D 2*Yp^4+
        ((D.gj 2*Yp^4+D.gj 1*Yp^2+D.gj 0)*Yp).derivative := by
  let x := BinaryIRSProfile.domain i
  let π := X-C x
  let y := D.y i
  have ep : π∣Yp-C y := dvd_iff_isRoot.mpr (by rw [IsRoot,eval_sub,eval_C,ey,sub_self])
  have b : π∣D.gj 1 := dvd_iff_isRoot.mpr (native_middle_root_of_high_site i hi)
  have c : π^3∣D.gj 2*C y^4+D.gj 1*C y^2+D.gj 0 :=
    (pow_dvd_pow _ (by omega : 3≤2*D.k i-1)).trans (recv47 D i)
  apply lift47 ep c b
  · have u : π^2∣(D.A0sh y 1).comp (X^2) := (pow_dvd_comp_X_sq_iff _ x 1).mpr
      ((pow_dvd_pow _ (show 1≤ D.k i-(1:Fin 3).val by norm_num;omega)).trans (D.local_shifted_ords i 1).1)
    convert u using 1
    rw [derivative_mul,derivative_C,mul_zero,add_zero,gj_derivative]
    simp [A0sh,Bsh,Mi,y]
    ring
  · have u : π^4∣(D.A0sh y 0).comp (X^2) := (pow_dvd_comp_X_sq_iff _ x 2).mpr
      ((pow_dvd_pow _ (show 2≤ D.k i-(0:Fin 3).val by norm_num;omega)).trans (D.local_shifted_ords i 0).1)
    convert u using 1
    simp only [derivative_mul,derivative_add,derivative_fourth,derivative_square,
      derivative_C,mul_zero,add_zero,gj_derivative]
    simp [A0sh,Bsh,Mi,y]
    ring

theorem loc_squarefree47 (A : Finset I) : Squarefree (loc A) := by
  intro x div
  obtain ⟨r,h⟩ := div
  have xh : loc A ∣ (x*r)^2 := ⟨r, by rw [h];ring⟩
  obtain ⟨p,hp⟩ := loc_sq _ _ xh
  have n : x*r≠0 := by
    intro e
    apply loc_nonzero A
    rw [h,mul_assoc,e,mul_zero]
  have e : x*p=1 := by
    apply mul_left_cancel₀ n
    rw [mul_one,show x*r*(x*p)=loc A*p by rw [h];ring]
    exact hp.symm
  exact ⟨⟨x,p,e,by rw [mul_comm,e]⟩,rfl⟩

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixJetNative47

-- Source unit FourthMatrixWide47.lean
section UnitOfFourthMatrixWide47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

def Wide : Prop := ∀z∈S,250000≤(denominator (f.a z)).natDegree
theorem Wide.restrict {f : Family47 S q} (w : f.Wide) {U : Finset K} (sub : U⊆S) :
    (f.restrict sub).Wide := fun z hz => w z (sub hz)

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixWide47

-- Source unit FourthMatrixHard47.lean
section UnitOfFourthMatrixHard47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

def Wider : Prop := ∀z∈S,273000≤(denominator (f.a z)).natDegree
theorem Wider.restrict {f : Family47 S q} (w : f.Wider) {U : Finset K} (sub : U⊆S) :
    (f.restrict sub).Wider := fun z hz => w z (sub hz)

def Seed47 : Prop :=
  ∀ (T : Finset K), T⊆S → 85≤ T.card → ∀ A : K[X],
    (∀z∈T,A∣f.a z) → ∀z∈S,A∣f.a z

def Hard : Prop := f.Wide ∧ f.Seed47 ∧ ∃ r : f.Rich, ∀z∈S, f.b z≠0 ∧
  ∃ D : KerD45Data, ∃ _s : KerD45Syzygy D,
    f.a z=D.gj 2 ∧ f.H*f.b z=D.gj 1 ∧ f.c z=D.gj 0 ∧ f.H=loc (nativeHighSites D) ∧
    (cost D+(D.n0+D.n1)≤308000 ∧ 100*cost D+161*(D.n0+D.n1)≤30953600) ∧ D.n0+D.n1≤9150 ∧
    r.M0 z=Mi D 0 ∧ r.M1 z=Mi D 1 ∧ r.M2 z=Mi D 2

theorem Hard.restrict {f : Family47 S q} (h : f.Hard) {U : Finset K} (sub : U⊆S) :
    (f.restrict sub).Hard := by
  obtain ⟨wide,seed,r,hard⟩ := h
  refine ⟨wide.restrict sub,?_,r.restrict sub,fun z hz => hard z (sub hz)⟩
  intro T t n A all z hz
  exact seed T (Finset.Subset.trans t sub) n A all z (sub hz)

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMatrixHard47

-- Source unit FourthVBase47.lean
section UnitOfFourthVBase47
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
namespace V47
abbrev Vec := Bool → K[X]
abbrev Mat := Bool → Bool → K[X]
def ht (p : Vec) : ℕ := max (p false).natDegree (p true).natDegree
def prim (p : Vec) : Prop := IsCoprime (p false) (p true)
noncomputable def det (p d : Vec) := p true*d false+p false*d true
noncomputable def sq (p : Vec) : Vec := fun i => p i^2
noncomputable def row (M : Mat) (i : Bool) : Vec := M i
noncomputable def col (M : Mat) (j : Bool) : Vec := fun i => M i j
noncomputable def atx (p : Vec) (x : K[X]) : K[X] := p false+x*p true

theorem at_le (p : Vec) (i : Bool) : (p i).natDegree ≤ ht p := by
  cases i
  · exact le_max_left .. 
  · exact le_max_right ..

theorem le_ht {p : Vec} {n : ℕ} (h : ∀ i,(p i).natDegree≤ n) : ht p ≤ n :=
  max_le (h false) (h true)

theorem ach (p : Vec) : ∃ i,(p i).natDegree=ht p := by
  unfold ht
  rcases le_total (p false).natDegree (p true).natDegree with h|h
  · exact ⟨true,(max_eq_right h).symm⟩
  · exact ⟨false,(max_eq_left h).symm⟩

theorem prim.live {p : Vec} (a : prim p) : ∃ i,p i≠0 ∧ (p i).natDegree=ht p := by
  obtain ⟨i,h⟩ := ach p
  by_cases n : p i≠0
  · exact ⟨i,n,h⟩
  have ez : ht p=0 := by rw [←h,not_ne_iff.mp n,natDegree_zero]
  have yes : ∃ k,p k≠0 := by
    by_contra! no
    obtain ⟨s,t,e⟩ := a
    simp [no] at e
  obtain ⟨k,y⟩ := yes
  exact ⟨k,y,le_antisymm (at_le _ _) (by rw [ez];omega)⟩

theorem ht_sq (p : Vec) : ht (sq p)=2*ht p := by
  unfold ht sq
  simp only [natDegree_pow]
  omega

theorem prim.squared {p : Vec} (a : prim p) : prim (sq p) := by
  exact IsCoprime.pow a

theorem prim.remove {p : Vec} (cp : prim p) {z u:K[X]}
    (h : ∀ i,z∣p i*u) : z∣u := by
  obtain ⟨s,t,e⟩ := cp
  have f := dvd_add (dvd_mul_of_dvd_right (h false) s) (dvd_mul_of_dvd_right (h true) t)
  rw [←mul_assoc,←mul_assoc,←add_mul,e,one_mul] at f
  exact f

theorem prim.factor {p d : Vec} (cp : prim p) (e : det p d=0) :
    ∃ r : K[X],∀ i, d i=p i*r := by
  obtain ⟨s,t,one⟩ := cp
  have cr : p true*d false=p false*d true := by
    unfold det at e
    simpa [CharTwo.sub_eq_add] using sub_eq_zero.mp (show p true*d false-p false*d true=0 by rw [CharTwo.sub_eq_add];exact e)
  refine ⟨s*d false+t*d true,?_⟩
  rintro (_|_)
  · linear_combination -(d false)*one+t*cr
  · linear_combination -(d true)*one-s*cr

theorem prim.reduced (p : Vec) (nz : p false≠0 ∨ p true≠0) :
    ∃ e : K[X], ∃ r : Vec, e≠0 ∧ (∀i,p i=e*r i) ∧ prim r ∧ e.natDegree+ht r=ht p := by
  obtain ⟨e,a,b,en,af,at',cop⟩ := reduce47 _ _ nz
  let r : Vec := fun i => if i then b else a
  have rr (i : Bool) : p i=e*r i := by cases i;exact af;exact at'
  have cp : prim r := cop
  obtain ⟨i,ni,hi⟩ := cp.live
  refine ⟨e,r,en,rr,cp,le_antisymm ?_ (le_ht ?_)⟩
  · rw [←hi,←natDegree_mul en ni,←rr]
    exact at_le _ _
  · intro j
    rw [rr]
    exact natDegree_mul_le.trans (Nat.add_le_add_left (at_le _ _) _)

theorem det_deg (p d : Vec) : (det p d).natDegree ≤ ht p+ht d := by
  unfold det
  apply (natDegree_add_le _ _).trans
  exact max_le (natDegree_mul_le.trans (Nat.add_le_add (at_le _ _) (at_le _ _)))
    (natDegree_mul_le.trans (Nat.add_le_add (at_le _ _) (at_le _ _)))

end V47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVBase47

-- Source unit FourthVPack47.lean
section UnitOfFourthVPack47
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

noncomputable def msg47 (f : Family47 S q) : Vec := fun i => if i then f.Y1 else f.Y0
noncomputable def CM47 (t : Pack47 f False) : Mat :=
  fun i j => if i then (if j then t.c₃ else t.c₂) else (if j then t.c₁ else t.c₀)

structure Duo47 (f : Family47 S q) where
  t : Pack47 f False
  e : K[X]
  g : K[X]
  p : Vec
  d : Vec
  en : e≠0
  gn : g≠0
  pp : prim p
  dd : prim d
  tf : t.R=e*p false
  tt : t.T=e*p true
  gf : t.U=g*d false
  gt : t.W=g*d true
  vt : t.V=0
  pe : e.natDegree + ht p ≤ 308000
  dg : g.natDegree + ht d ≤ 308000
  nz : det (V47.sq p) d≠0
  jet : ∀i j,f.H^3∣CM47 t i j+e*p j*(msg47 f i)^4 + f.H*(g*d i)*(msg47 f j)^2

theorem Pack47.jet47 (t : Pack47 f False) (hq:q=1∨q=2) (hs:4≤ S.card) :
    ∀ i j,f.H^3∣CM47 t i j+(if j then t.T else t.R)*(msg47 f i)^4+
      f.H*(if i then t.W else t.U)*(msg47 f j)^2 := by
  have v := (t.high id).1
  have all (z:K) (_ : z∈S) :
      f.H^3∣cubic47 (zc47 q z)
       (t.c₀+t.R*f.Y0^4+f.H*t.U*f.Y0^2) (t.c₁+t.T*f.Y0^4+f.H*t.U*f.Y1^2)
       (t.c₂+t.R*f.Y1^4+f.H*t.W*f.Y0^2) (t.c₃+t.T*f.Y1^4+f.H*t.W*f.Y1^2) := by
    have e := t.contact z
    rw [add_assoc,zc47,formCubic47,v] at e
    convert e using 1
    unfold cubic47 zc47
    ring
  obtain ⟨a,b,c,d⟩ := cubic47_dvd hq hs all
  rintro (_|_) (_|_)
  · exact a
  · exact b
  · exact c
  · exact d

theorem Pack47.duo (t : Pack47 f False) (hq:q=1∨q=2) (hs:4≤ S.card) :
    Nonempty (Duo47 f) := by
  let r : Vec := fun i => if i then t.T else t.R
  let u : Vec := fun i => if i then t.W else t.U
  obtain ⟨vt,live⟩ := t.high id
  unfold rs47 at live
  rw [vt,mul_zero,sub_zero] at live
  have rn : r false≠0 ∨ r true≠0 := by
    change t.R≠0 ∨ t.T≠0
    by_contra! h
    simp [h.1,h.2] at live
  have un : u false≠0 ∨ u true≠0 := by
    change t.U≠0 ∨ t.W≠0
    by_contra! h
    simp [h.1,h.2] at live
  obtain ⟨e,p,en,ep,cp,pe⟩ := prim.reduced r rn
  obtain ⟨g,d,gn,gd,cd,dg⟩ := prim.reduced u un
  have ef : t.R=e*p false := ep false
  have et : t.T=e*p true := ep true
  have gf : t.U=g*d false := gd false
  have gt : t.W=g*d true := gd true
  refine ⟨t,e,g,p,d,en,gn,cp,cd,ef,et,gf,gt,vt,?_,?_,?_,?_⟩
  · rw [pe]
    exact max_le t.rd t.td
  · rw [dg]
    exact max_le t.ud t.wd
  · intro no
    apply live
    rw [ef,et,gf,gt]
    unfold det V47.sq at no
    linear_combination e^2*g*no
  · intro i j
    rw [←ep,←gd]
    exact t.jet47 hq hs i j

namespace Duo47
variable (a : Duo47 f)
noncomputable def M : Mat := CM47 a.t
theorem cd (i j:Bool) : (a.M i j).natDegree ≤ 4502300 := by
  cases i <;> cases j
  · exact a.t.c0d
  · exact a.t.c1d
  · exact a.t.c2d
  · exact a.t.c3d

theorem root_out (hs : 100000000≤ S.card)
    (N : Vec) (T : K[X]) (tn : T≠0)
    (eq : ∀i j, T^4*a.M i j+a.e*a.p j*(N i)^4+f.H*(a.g*a.d i)*T^2*(N j)^2=0) :
    False := by
  have := a.t.card
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0< a.t.I₀.card)
  obtain ⟨g,ha,hb,hc⟩ := a.t.factor z hz
  have a0 := eq false false
  have b0 := eq false true
  have a1 := eq true false
  have b1 := eq true true
  change T^4*a.t.c₀+_+_=0 at a0
  change T^4*a.t.c₁+_+_=0 at b0
  change T^4*a.t.c₂+_+_=0 at a1
  change T^4*a.t.c₃+_+_=0 at b1
  let x := C (z^q)
  apply f.noRoot z (a.t.sub hz) (N false+x*N true) T tn
  rw [ha,hb,hc,a.tf,a.tt,a.gf,a.gt,a.vt,
    show (N false+x*N true)^4=((N false+x*N true)^2)^2 by ring,
    add_pow_char _ _ 2,add_pow_char _ _ 2]
  change g*ax47 (x^2) _ _ * _ + f.H*(g*bx47 (x^2) _ _ _)*_*_ + g*cubic47 (x^2) _ _ _ _*_=0
  unfold ax47 bx47 cubic47
  linear_combination g*a0+g*x^2*b0+g*x^4*a1+g*x^6*b1
end Duo47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVPack47

-- Source unit FourthVLink47.lean
section UnitOfFourthVLink47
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
noncomputable def O : Vec := fun i => det a.p (a.M i)

noncomputable def B : K[X] := det a.p (V47.sq (msg47 f))

theorem oh (i : Bool) : f.H^3∣a.O i+f.H*a.g*a.d i*a.B := by
  obtain ⟨l,h⟩ := a.jet i false
  obtain ⟨r,k⟩ := a.jet i true
  refine ⟨a.p true*l+a.p false*r,?_⟩
  unfold O B det V47.sq M
  linear_combination a.p true*h + a.p false*k -
    a.e*a.p false*a.p true*(msg47 f i)^4*CharTwo.two_eq_zero (R:=K[X])

theorem od : ht a.O ≤ ht a.p+4502300 := by
  apply le_ht
  intro i
  exact (det_deg a.p (a.M i)).trans (Nat.add_le_add_left (le_ht (a.cd i)) _)

theorem dz : det a.d a.O=0 := by
  have div : f.H^3∣det a.d a.O := by
    obtain ⟨l,h⟩ := a.oh false
    obtain ⟨r,k⟩ := a.oh true
    refine ⟨a.d true*l+a.d false*r,?_⟩
    unfold det
    linear_combination a.d true*h+a.d false*k-
      a.d true*a.d false*f.H*a.g*a.B*CharTwo.two_eq_zero (R:=K[X])
  by_contra n
  have he := natDegree_le_of_dvd div n
  rw [natDegree_pow] at he
  have := det_deg a.d a.O
  have := f.hd
  have := a.pe
  have := a.dg
  have := a.od
  omega

structure Link where
  L : K[X]
  err : K[X]
  rel : ∀ i,a.O i=f.H*a.d i*L
  low : L=a.g*a.B+f.H^2*err
  ld : L.natDegree+ht a.d+f.H.natDegree≤4502300+ht a.p

theorem link : Nonempty a.Link := by
  obtain ⟨r,rr⟩ := a.dd.factor a.dz
  have d : f.H^3∣r+f.H*a.g*a.B := by
    apply a.dd.remove
    intro i
    convert a.oh i using 1
    rw [rr];ring
  obtain ⟨s,hs⟩ := d
  let L := a.g*a.B+f.H^2*s
  have rl : r=f.H*L := by
    unfold L
    linear_combination hs-f.H*a.g*a.B*CharTwo.two_eq_zero (R:=K[X])
  have rel (i : Bool) : a.O i=f.H*a.d i*L := by rw [rr,rl];ring
  refine ⟨L,s,rel,rfl,?_⟩
  by_cases zero : L=0
  · rw [zero,natDegree_zero]
    have := a.dg
    have := f.hu
    omega
  obtain ⟨i,ni,n⟩ := a.dd.live
  have u := (at_le a.O i).trans a.od
  rw [rel,natDegree_mul (mul_ne_zero f.hn ni) zero,natDegree_mul f.hn ni,n] at u
  omega
end Duo47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVLink47

-- Source unit FourthVWidth47.lean
section UnitOfFourthVWidth47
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
theorem flat_of (h : (a.p false*a.p true).derivative=0) :
    ∀i,(a.p i).derivative=0 := by
  have d : det a.p (fun i => (a.p i).derivative)=0 := by
    unfold det
    rw [derivative_mul,mul_comm (a.p false).derivative] at h
    exact h
  obtain ⟨r,rr⟩ := a.pp.factor d
  intro i
  have v : a.p i∣(a.p i).derivative := ⟨r,rr i⟩
  by_cases z : (a.p i).natDegree=0
  · exact derivative_of_natDegree_zero z
  exact by_contra (fun ne => (natDegree_derivative_lt z).not_ge (natDegree_le_of_dvd v ne))

theorem denom_add {F : Type*} [Field F] [CharP F 2] {h p e : F[X]} (en : e≠0) (hn : h≠0) (pn : p≠0)
    (dp : p.derivative=0) :
    (denominator (h*e*p)).natDegree+p.natDegree ≤ (h*e*p).natDegree ∧
    (denominator (h*e*p)).natDegree ≤ h.natDegree+(denominator e).natDegree := by
  let G (x:F[X]) := EuclideanDomain.gcd x x.derivative
  have ng {x:F[X]} (n : x≠0) : G x≠0 := by
    intro z
    have d : G x∣x := EuclideanDomain.gcd_dvd_left ..
    exact n (by simpa [z] using d)
  have f {x:F[X]} (n : x≠0) :
      (G x).natDegree+(denominator x).natDegree=x.natDegree := by
    let g := EuclideanDomain.gcd x x.derivative
    have ga : g∣x := EuclideanDomain.gcd_dvd_left _ _
    have gn : g≠0 := fun z => n (by simpa [z] using ga)
    have fact : g*denominator x=x := EuclideanDomain.mul_div_cancel' gn ga
    change g.natDegree + _ = _
    rw [←natDegree_mul gn (denominator_nonzero_and_relation x n).1,fact]
  have dvd : G e*p ∣ G (h*e*p) := by
    apply EuclideanDomain.dvd_gcd
    · exact mul_dvd_mul (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left e e.derivative) h) (dvd_refl _)
    rw [derivative_mul,dp,mul_zero,add_zero,derivative_mul]
    exact mul_dvd_mul (dvd_add
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left e e.derivative) h.derivative)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right e e.derivative) h)) (dvd_refl _)
  have ne := mul_ne_zero (mul_ne_zero hn en) pn
  have g := natDegree_le_of_dvd dvd (ng ne)
  rw [natDegree_mul (ng en) pn] at g
  have h1 := f ne
  have h2 := f en
  rw [natDegree_mul (mul_ne_zero hn en) pn,natDegree_mul hn en] at h1 ⊢
  omega

theorem factored (z : K) (hz : z∈a.t.I₀) :
    ∃ h:K[X],f.a z=h*a.e*atx a.p (zc47 q z) ∧
    f.b z=h*a.g*atx a.d ((zc47 q z)^2) ∧
    f.c z=h*cubic47 (zc47 q z) a.t.c₀ a.t.c₁ a.t.c₂ a.t.c₃ := by
  obtain ⟨h,ha,hb,hc⟩ := a.t.factor z hz
  refine ⟨h,?_,?_,hc⟩
  · rw [ha,a.tf,a.tt];unfold ax47 atx;ring
  · rw [hb,a.gf,a.gt,a.vt];unfold bx47 atx;ring

theorem linearDeg (p : Vec) {n : ℕ} (hq : q=1∨q=2) {J : Finset K}
    (hs : 4≤ J.card) (h : ∀z∈J,(atx p (zc47 q z)).natDegree≤ n) :
    ht p ≤ n := by
  have c (z : K) (hz : z∈J) :
      (cubic47 (zc47 q z) (p false) (p true) 0 0).natDegree≤ n := by
    simpa [cubic47,atx] using h z hz
  obtain ⟨d,e,_⟩ := cubic47_deg hq hs c
  exact max_le d e

theorem psmall (flat : ∀i,(a.p i).derivative=0) (wide : f.Wider)
    (hq : q=1∨q=2) (hs : 100000000≤ S.card) :
    ht a.p ≤ 35000 := by
  have := a.t.card
  apply linearDeg _ hq (by omega : 4≤ a.t.I₀.card)
  intro z hz
  obtain ⟨h,ha,_⟩ := a.factored z hz
  have an := f.an z (a.t.sub hz)
  have ad := f.ad z (a.t.sub hz)
  have lb := wide z (a.t.sub hz)
  rw [ha] at an ad lb
  have dp : (atx a.p (zc47 q z)).derivative=0 := by
    rw [atx,derivative_add,derivative_mul,derivative_of_natDegree_zero (zc47_deg q z),flat,flat]
    ring
  have := (denom_add a.en (left_ne_zero_of_mul (left_ne_zero_of_mul an))
      (right_ne_zero_of_mul an) dp).1
  omega
end Duo47
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVWidth47
