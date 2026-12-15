import ProximityPrize.SubmissionBinaryLower.GroupOfFourthShiftOrder47
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47

-- Source unit FourthShiftBridge47.lean
section UnitOfFourthShiftBridge47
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
namespace Twin.Cool.Link
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} (v : Link p)
structure Bridge (v : Link p) where
  W : K[X]
  H : K[X]
  U : K[X]
  HH : H^2=(D.gj 2*(p.n*loc (low D))).derivative
  UU : U^2=(loc (off S)*W).derivative
  gw : v.G*v.w=delta S*(W+p.n*loc (low D)*f.E^2*loc (low D)*loc (off S)^2*f.Δ*p.c)

theorem bridge : Nonempty (Bridge v) := by
  obtain ⟨V,hV⟩ := v.gwDiv (algebraMap K (AlgebraicClosure K))
  let C0 := p.n*loc (low D)*f.E^2*loc (low D)*loc (off S)^2*f.Δ*p.c
  let W := V+C0
  obtain ⟨H,h⟩ := (derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (D.gj 2*(p.n*loc (low D))))
  obtain ⟨U,u⟩ := (derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (loc (off S)*W))
  refine ⟨⟨W,H,U,h.symm,u.symm,?_⟩⟩
  change _=delta S*(V+C0+C0)
  rw [add_assoc,CharTwo.add_self_eq_zero,add_zero,hV]

namespace Bridge
variable {v : Link p} (b : Bridge v)

theorem Wrel :
   f.Δ*b.W=p.n*loc (low D)*f.E*loc (off S)*
     (f.E*loc (low D)*f.B+loc (off S)*b.H^2*f.Z0) := by
  have g : v.G*v.w=p.n*loc (low D)*f.E*(p.α*v.w)+loc (off S)*b.H^2*v.w^2 := by rw [G,b.HH];ring
  rw [b.gw,v.wa,v.ws,«Y»,←f.dd] at g
  apply mul_left_cancel₀ f.dn
  linear_combination g

theorem squareW :
   v.G^2=delta S*(D.gj 2*(p.n*loc (low D))*(loc (off S)*b.W)).derivative := by
  let Xn := p.n*loc (low D)
  let O := loc (off S)
  let T := D.gj 2*loc (low D)*O*f.Δ*p.c
  have e : D.gj 2*Xn*O*v.w*v.G=delta S*(D.gj 2*Xn*(O*b.W))+
       delta S*(Xn*f.E*O)^2*T := by
    unfold Xn O T
    unfold O
    linear_combination D.gj 2*(p.n*loc (low D))*loc (off S)*b.gw
  have h := v.gsig
  rw [e,derivative_add,derivative_mul (f:=delta S),
      derivative_mul (f:=delta S*(Xn*f.E*O)^2),
      derivative_mul (f:=delta S) (g:=(Xn*f.E*O)^2),
      derivative_square,←f.dd,derivative_square] at h
  unfold Xn O T at h
  unfold O at h
  rw [←f.dd]
  linear_combination h+f.Δ^2*(p.n*loc (low D))^2*f.E^2*loc (off S)^2*
    (D.gj 2*loc (low D)*loc (off S)*f.Δ*p.c).derivative*CharTwo.two_eq_zero (R:=K[X])

include b in
theorem gDiv : f.Δ∣v.G := by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
  rw [f.dd,b.squareW]
  exact dvd_mul_right _ _

theorem ak : f.E*p.α*v.G=delta S*(D.gj 2*b.U^2+
   f.E^2*loc (low D)*loc (off S)^3*f.Δ*p.c*b.H^2) := by
  have h := b.squareW
  rw [derivative_mul,←b.HH,←b.UU] at h
  have k : v.G= p.n*loc (low D)*f.E*p.α + loc (off S)*b.H^2*v.w := by rw [b.HH]; rfl
  have g := b.gw
  apply mul_left_cancel₀ (mul_ne_zero p.nn (loc_nonzero (low D)))
  linear_combination h-v.G*k-loc (off S)*b.H^2*g-
    (delta S*f.E^2*p.n*loc (low D)^2*loc (off S)^3*f.Δ*p.c*b.H^2)*CharTwo.two_eq_zero (R:=K[X])
end Bridge
end Twin.Cool.Link

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftBridge47

-- Source unit FourthShiftNorm47.lean
section UnitOfFourthShiftNorm47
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
set_option maxHeartbeats 320000 in
theorem ph_just47 (S : KerD45Syzygy D) :
   loc (highPlaneSites S)^3∣ph S := by
  apply loc_dvd_pow
  intro j hj
  let u := X-C (BinaryIRSProfile.domain j)
  let y := C (D.y j)
  let W := S.R+delta S*y
  obtain ⟨hit,k⟩ := Finset.mem_filter.mp hj
  have hw : u∣W := by
    have e := (Finset.mem_filter.mp hit).2
    rw [KerD45Syzygy.isU0,U_eval] at e
    unfold u W y delta
    rw [dvd_iff_isRoot,IsRoot,eval_add,eval_mul,eval_C,eval_comp,eval_pow,eval_X,add_comm]
    exact e
  have hb : u∣D.gj 1 := by
    rw [←pow_one u]
    exact (pow_dvd_pow _ (by omega : 1≤2*D.k j-3)).trans
      (B6407HighThreeProfile.native_middle_contact (D:=D) j)
  have hc : u^3∣D.gj 2*y^4+D.gj 1*y^2+D.gj 0 :=
    (pow_dvd_pow _ (by omega : 3≤2*D.k j-1)).trans (recv47 D j)
  have e : ph S=D.gj 2*W^4+D.gj 1*(delta S)^2*W^2+
      (delta S)^4*(D.gj 2*y^4+D.gj 1*y^2+D.gj 0) := by
    unfold ph polyF W
    rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
    linear_combination -((delta S)^4*(D.gj 2*y^4+D.gj 1*y^2))*CharTwo.two_eq_zero (R:=K[X])
  rw [e]
  apply dvd_add _ (dvd_mul_of_dvd_right hc _)
  apply dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide : 3≤4)).trans (pow_dvd_pow_of_dvd hw 4)) _)
  have hb2 := mul_dvd_mul (dvd_mul_of_dvd_left hb ((delta S)^2)) (pow_dvd_pow_of_dvd hw 2)
  rw [←pow_succ' u 2] at hb2
  exact hb2

theorem at4_dvd47 {F : Type*} [Field F] [IsAlgClosed F] (i : K →+* F)
    {A B : K[X]} (an : A≠0) (v : ∀ x : F, At4 i x B (v4 i x A)) : A∣B := by
  by_cases z : B=0
  · rw [z]; exact dvd_zero _
  apply (Polynomial.map_dvd_map' i).mp
  apply ((IsAlgClosed.splits _).dvd_iff_roots_le_roots (mapN i an) (mapN i z)).mpr
  rw [Multiset.le_iff_count]
  intro y
  rw [count_roots,count_roots]
  have h := v y z
  unfold v4 mult at h
  omega

theorem loc_linear47 (S : KerD45Syzygy D) {A B : K[X]} (an : A≠0)
    (div : A^2∣loc (highPlaneSites S)*B^2) : A∣B := by
  let i := algebraMap K (AlgebraicClosure K)
  apply at4_dvd47 i an
  intro x bn
  have h := vdvd i x (mul_ne_zero (loc_nonzero _) (pow_ne_zero _ bn)) div
  rw [vpow i x an,vmul i x (loc_nonzero _) (pow_ne_zero _ bn),vpow i x bn] at h
  have := vsplit i x S
  have := vnode i x
  have := vnn i x (loc (low D))
  have := vnn i x (loc (off S))
  omega

namespace Twin.Cool
variable {S : KerD45Syzygy D} {f : Twin S} (p : Cool f)

theorem fnorm (ρ : K[X]) (pf : ph S=loc (highPlaneSites S)^3*ρ) :
   (p.n*p.α^2)^2*ρ =
      D.gj 2*f.E^2*loc (low D)^2*loc (highPlaneSites S)*(f.Δ*loc (off S)*f.Z0)^2+
      p.n^2*f.E*loc (low D)*loc (off S)^3*(delta S)^2*(f.Δ*f.B)^2 := by
  have ff := polyFt _ _ _ (delta S) S.R f.p f.q f.r f.p2 f.q2 f.r2
  rw [f.by0,f.za] at ff
  have g : D.gj 1*loc (low D)^2*f.E=loc (low D)*loc (off S)*loc (highPlaneSites S)*p.n^2 := by
    rw [f.mm,loc_split S,p.m2];ring
  have qh := p.qh
  unfold Q at qh
  rw [←qh]
  apply mul_left_cancel₀ (pow_ne_zero 3 (loc_nonzero (highPlaneSites S)))
  unfold ph at pf
  linear_combination (f.E*loc (low D))^2*ff-
    (f.E*loc (low D)*f.q)^2*pf+
    f.E*(delta S)^2*(f.Δ*loc (highPlaneSites S)*loc (off S)*f.B)^2*g

noncomputable def Uden :=
   C f.γ*D.gj 2*f.E*loc (low D)*loc (off S)*f.Δ*f.Z0+
   p.n*p.β^2*loc (low D)*loc (off S)^2*delta S*f.Δ*f.B

theorem uden : p.n*p.α^2∣p.Uden := by
  obtain ⟨ρ,pf⟩ := ph_just47 S
  have h := p.fnorm ρ pf
  have β := f.Hsq
  rw [p.hh,p.jj,loc_split S] at β
  have γ : (C f.γ)^2=C f.μ := by rw [←map_pow,f.mg]
  apply loc_linear47 S (mul_ne_zero p.nn (pow_ne_zero _ p.an))
  refine ⟨C f.μ*D.gj 2*ρ+loc (low D)*loc (off S)^3*(delta S)^2*(f.Δ*f.B)^2,?_⟩
  unfold Uden
  rw [add_pow_char _ _ 2]
  linear_combination -(C f.μ*D.gj 2)*h-
    (p.n^2*loc (low D)*loc (off S)^3*(delta S)^2*(f.Δ*f.B)^2)*β+
    loc (highPlaneSites S)*(D.gj 2*f.E*loc (low D)*loc (off S)*f.Δ*f.Z0)^2*γ-
    ((p.n*p.α^2)^2*loc (low D)*loc (off S)^3*(delta S)^2*(f.Δ*f.B)^2)*CharTwo.two_eq_zero (R:=K[X])
end Twin.Cool

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftNorm47

-- Source unit FourthShiftDual47.lean
section UnitOfFourthShiftDual47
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
namespace Twin.Cool.Link
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} (v : Link p)
theorem dnrm :
   p.n*f.E*p.Uden=C f.γ*D.gj 2*f.E*v.w^2+p.n^2*p.β^2*loc (off S)*delta S*
      (p.α*v.w+f.E*f.Δ*loc (low D)*loc (off S)^2*delta S*p.c) := by
  rw [Uden,v.ws,«Y»,v.wa]
  linear_combination -(p.n^2*p.β^2*f.E*f.Δ*loc (low D)*loc (off S)^3*(delta S)^2*p.c)*
      CharTwo.two_eq_zero (R:=K[X])

namespace Bridge
variable {v : Link p} (b : Bridge v)

noncomputable def Fdual (θ : K[X]) :=
    θ*f.E*b.H*v.w+p.n*p.β*delta S*b.U

theorem dual_id (θ : K[X]) (ht : θ^2=C f.γ) :
   D.gj 2*(b.Fdual θ)^2 =
     (p.n*f.E*p.α)^2*(p.n*p.β^2*delta S*loc (low D))+
       f.E^2*b.H^2*p.n*p.Uden := by
  have k : v.G= p.n*loc (low D)*f.E*p.α + loc (off S)*b.H^2*v.w := by rw [b.HH];rfl
  rw [Fdual,add_pow_char _ _ 2,mul_pow (θ*f.E*b.H),mul_pow (θ*f.E),mul_pow θ,ht]
  linear_combination -f.E*b.H^2*v.dnrm-
    p.n^2*p.β^2*delta S*b.ak+
    p.n^2*p.β^2*delta S*f.E*p.α*k-
    p.n^2*p.β^2*(delta S)^2*loc (off S)^3*b.H^2*f.E^2*loc (low D)*f.Δ*p.c*
      CharTwo.two_eq_zero (R:=K[X])

theorem dual_dvd (θ : K[X]) (ht : θ^2=C f.γ) :
   (p.n*f.E*p.α)^2∣D.gj 2*(b.Fdual θ)^2 := by
  rw [b.dual_id θ ht]
  apply dvd_add (dvd_mul_right _ _)
  obtain ⟨D0,eq⟩ := p.uden
  rw [eq]
  use b.H^2*D0
  ring

end Bridge
end Twin.Cool.Link

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftDual47

-- Source unit FourthShiftGcd47.lean
section UnitOfFourthShiftGcd47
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
namespace Twin

theorem core47_flat {F : Type*} [Field F] [CharP F 2] (a : F[X]) :
    (core47 a).derivative=0 := by
  let g := core47 a
  have ga : g∣a := EuclideanDomain.gcd_dvd_left a a.derivative
  have gd : g∣a.derivative := EuclideanDomain.gcd_dvd_right a a.derivative
  have eg := congrArg derivative (EuclideanDomain.gcd_eq_gcd_ab a a.derivative)
  simp only [derivative_add,derivative_mul,derivative_twice_zero,zero_mul,zero_add] at eg
  have dg : g∣g.derivative := by
    change g∣(EuclideanDomain.gcd a a.derivative).derivative
    rw [eg]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left gd _) (dvd_mul_of_dvd_left ga _))
      (dvd_mul_of_dvd_left gd _)
  by_cases h : g.natDegree=0
  · exact derivative_of_natDegree_zero h
  by_contra nz
  exact ((Nat.not_le_of_lt (natDegree_derivative_lt h)) (natDegree_le_of_dvd dg nz))

theorem core47_nonzero {F : Type*} [Field F] {a : F[X]} (an : a≠0) : core47 a≠0 := by
  have d : core47 a∣a := EuclideanDomain.gcd_dvd_left a a.derivative
  intro h;rw [h] at d;exact an (zero_dvd_iff.mp d)

theorem core47_div {F : Type*} [Field F] [CharP F 2] {a R : F[X]}
    (d : (a*R).derivative=0) : a∣core47 a*R := by
  rw [derivative_mul] at d
  have dv : a∣a.derivative*R := by
    rw [(eq_neg_of_add_eq_zero_left d).trans (CharTwo.neg_eq _)]
    exact dvd_mul_right _ _
  rw [core47,EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm a.derivative]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left dv _)

theorem core47_square {F : Type*} [Field F] [CharP F 2] {a b c g : F[X]}
    (gs : g^2=core47 a) (dv : c^2∣a*b^2) : c∣g*b := by
  obtain ⟨r,h⟩ := dv
  have e := congrArg derivative h
  rw [derivative_mul,derivative_square,mul_zero,add_zero,derivative_mul,
    derivative_square,zero_mul,zero_add] at e
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
  rw [mul_pow,gs,core47,EuclideanDomain.gcd_eq_gcd_ab,add_mul,
      mul_right_comm a _ (b^2),mul_right_comm a.derivative _ (b^2),h,e]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

namespace Cool.Link.Bridge
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p} (b : Bridge v)

theorem bridge_dvd (θ g : K[X]) (ht : θ^2=C f.γ)
    (gs : g^2=core47 (D.gj 2)) : p.n*f.E*p.α∣g*b.Fdual θ :=
  core47_square gs (b.dual_dvd θ ht)
end Cool.Link.Bridge
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftGcd47

-- Source unit FourthShiftLowJet47.lean
section UnitOfFourthShiftLowJet47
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
namespace Twin.Cool.Link.Bridge
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable (b : Bridge v)
structure Fuse (b : Bridge v) where
  θ : K
  g : K[X]
  h : K[X]
  D0 : K[X]
  ht : (C θ)^2=C f.γ
  gs : g^2=core47 (D.gj 2)
  gn : g≠0
  lh : g*b.Fdual (C θ)=p.n*f.E*p.α*h
  norm : p.Uden=p.n*p.α^2*D0

theorem fuse : Nonempty (Fuse b) := by
  let θ := (frobeniusEquiv K 2).symm f.γ
  have ht : (C θ)^2=C (R:=K) f.γ := by rw [←map_pow,show θ^2=f.γ from frobeniusEquiv_symm_pow_p _ _ _]
  obtain ⟨g,gg⟩ := (derivative_eq_zero_iff_sq _).mp (core47_flat (D.gj 2))
  have gn := core47_nonzero D.g2_ne_zero
  have n : g≠0 := by intro h;rw [gg,h,zero_pow (by decide : 2≠0)] at gn;contradiction
  obtain ⟨h,lh⟩ := b.bridge_dvd (C θ) g ht gg.symm
  obtain ⟨D0,eq⟩ := p.uden
  exact ⟨⟨θ,g,h,D0,ht,gg.symm,n,lh,eq⟩⟩

namespace Fuse
variable {b : Bridge v} (z : Fuse b)

theorem ah : D.gj 2*z.h^2=z.g^2*(p.n*p.β^2*delta S*loc (low D)+b.H^2*z.D0) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero p.nn f.en) p.an))
  have h := congrArg (fun x : K[X] => x^2) z.lh
  rw [mul_pow,mul_pow] at h
  have d := b.dual_id (C z.θ) z.ht
  rw [z.norm] at d
  linear_combination z.g^2*d-D.gj 2*h

theorem mh :
   f.E*p.α*(Ndom*z.h+C z.θ*z.g*b.H*loc (low D)*loc (off S)*S.R)=
    z.g*delta S*(C z.θ*f.E*b.H*loc (low D)*loc (off S)*v.r+Ndom*p.β*b.U) := by
  apply mul_left_cancel₀ p.nn
  have h := z.lh
  unfold Fdual at h
  linear_combination -Ndom*h+z.g*C z.θ*f.E*b.H*v.mw+
    (z.g*C z.θ*f.E*b.H*p.n*loc (low D)*loc (off S)*p.α*S.R)*CharTwo.two_eq_zero (R:=K[X])

theorem d0sig :
   b.H^2*(D.gj 2*z.D0).derivative=b.H^2*p.β^2*delta S := by
  let a := D.gj 2
  have e : (a*z.h)^2=z.g^2*(p.β^2*delta S*(a*(p.n*loc (low D)))+b.H^2*(a*z.D0)) := by
    unfold a
    linear_combination D.gj 2*z.ah
  have d := congrArg derivative e
  rw [derivative_square,derivative_mul,derivative_square,zero_mul,zero_add,derivative_add,
     derivative_mul (f:=p.β^2*delta S),derivative_mul (f:=p.β^2) (g:=delta S),
     derivative_square,zero_mul,←f.dd,derivative_square,mul_zero,zero_add,zero_mul,zero_add,
     derivative_mul (f:=b.H^2),derivative_square,zero_mul,zero_add] at d
  have k := (mul_eq_zero.mp d.symm).resolve_left (pow_ne_zero _ z.gn)
  unfold a at k
  rw [←b.HH,f.dd] at k
  linear_combination k-p.β^2*delta S*b.H^2*CharTwo.two_eq_zero (R:=K[X])

end Fuse
end Twin.Cool.Link.Bridge

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftLowJet47

-- Source unit FourthShiftRho47.lean
section UnitOfFourthShiftRho47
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
namespace Twin.Cool
variable {S : KerD45Syzygy D} {f : Twin S} (p : Cool f)

theorem a4 : p.α^4=C f.μ*D.gj 2*f.E+Ndom*p.β^4 := by
  have h := f.Hsq
  rw [p.hh,p.jj,←pow_mul,←pow_mul] at h
  norm_num at h
  linear_combination -h - Ndom*p.β^4*CharTwo.two_eq_zero (R:=K[X])

theorem meb : Ndom*f.E*D.gj 1*loc (low D)^2=(Ndom*p.n)^2 := by
  rw [mul_pow,p.m2]
  linear_combination Ndom*f.E*f.mm

theorem mea : (Ndom*f.E*D.gj 2).derivative=p.α^4 := by
  have β := f.js
  rw [p.jj,←pow_mul] at β
  change p.β^4=(D.gj 2*f.E).derivative at β
  rw [show Ndom*f.E*D.gj 2=Ndom*(D.gj 2*f.E) by ring,derivative_mul,f.md,←β,p.a4];ring

include p in
theorem meb_d : (Ndom*f.E*D.gj 1).derivative=0 := by
  have h := congrArg derivative p.meb
  rw [derivative_mul,derivative_square,mul_zero,add_zero,derivative_square] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (loc_nonzero _))

namespace Link
variable {p : Cool f} (v : Link p)
theorem mec : (Ndom*f.E*D.gj 0).derivative=v.r^4 := by
  have h := congrArg (fun x : K[X] => x^2) v.rs
  rw [mul_pow,mul_pow, mul_pow,f.r2, ←pow_mul] at h
  change (D.gj 1*D.gj 0).derivative*loc (low D)^2*f.E^2=p.n^2*v.r^4 at h
  have m : (D.gj 1*D.gj 0)*(loc (low D)*f.E)^2=p.n^2*(Ndom*f.E*D.gj 0) := by
    rw [p.m2];linear_combination D.gj 0*f.E^2*f.mm
  have e := congrArg derivative m
  rw [derivative_mul,derivative_square,mul_zero,add_zero,
     derivative_mul (f:=p.n^2),derivative_square,zero_mul,zero_add,mul_pow] at e
  apply mul_left_cancel₀ (pow_ne_zero 2 p.nn)
  linear_combination h-e

theorem norm_rho (ρ : K[X]) (pf : ph S=loc (highPlaneSites S)^3*ρ) :
    p.n^4*(f.E*loc (low D)*loc (off S)*ρ).derivative=v.w^4 := by
  have e : Ndom*f.E*ph S=
      Ndom*f.E*D.gj 2*S.R^4+Ndom*f.E*D.gj 1*(delta S*S.R)^2+
         Ndom*f.E*D.gj 0*(delta S)^4 := by unfold ph polyF;ring
  have d := congrArg derivative e
  have k : Ndom*f.E*ph S=loc (highPlaneSites S)^4*(f.E*loc (low D)*loc (off S)*ρ) := by
    rw [loc_split S,pf];ring
  rw [k,derivative_mul,derivative_fourth,zero_mul,zero_add,derivative_add,derivative_add,
    derivative_mul (g:=S.R^4),derivative_fourth,mul_zero,add_zero,derivative_mul (g:=(delta S*S.R)^2),derivative_square,
    mul_zero,add_zero,derivative_mul (g:=(delta S)^4),derivative_fourth,mul_zero,add_zero,
    p.mea,p.meb_d,zero_mul,add_zero,v.mec] at d
  have mm : loc (highPlaneSites S)*v.w=p.n*(p.α*S.R+delta S*v.r) := by
    apply mul_left_cancel₀ (mul_ne_zero (loc_nonzero (low D)) (loc_nonzero (off S)))
    have mw := v.mw
    rw [loc_split S] at mw
    linear_combination mw
  apply mul_left_cancel₀ (pow_ne_zero 4 (loc_nonzero (highPlaneSites S)))
  rw [←mul_pow _ v.w,mm,mul_pow,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow,mul_pow]
  linear_combination p.n^4*d

structure Root (v : Link p) where
  ρ : K[X]
  V : K[X]
  vn : V≠0
  pf : ph S=loc (highPlaneSites S)^3*ρ
  vw : v.w=p.n*V
  dv : (f.E*loc (low D)*loc (off S)*ρ).derivative=V^4

theorem root : Nonempty (Root v) := by
  obtain ⟨ρ,pf⟩ := ph_just47 S
  have q := v.norm_rho ρ pf
  have dv : p.n∣v.w :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 4≠0)).mp ⟨_,q.symm⟩
  obtain ⟨V,vw⟩ := dv
  rw [vw,mul_pow] at q
  exact ⟨⟨ρ,V,right_ne_zero_of_mul (vw ▸ v.wn),pf,vw,mul_left_cancel₀ (pow_ne_zero _ p.nn) q⟩⟩
end Link
end Twin.Cool

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftRho47

-- Source unit FourthShiftCoeff47.lean
section UnitOfFourthShiftCoeff47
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
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable (s : Root v) (b : Bridge v)
variable {F : Type*} [Field F] (i : K →+* F) (x : F)

theorem mvr : loc (highPlaneSites S)*s.V=p.α*S.R+delta S*v.r := by
  apply mul_left_cancel₀ (mul_ne_zero p.nn (mul_ne_zero (loc_nonzero (low D)) (loc_nonzero (off S))))
  have h := v.mw
  rw [s.vw,loc_split S] at h
  linear_combination h

theorem vv (sm : v4 i x p.n+v4 i x s.V< v4 i x (delta S)) :
    v4 i x p.α ≤ v4 i x s.V := by
  have g := vsplit i x S
  have u := vnode i x
  have m := vnn i x (loc (low D))
  have o := vnn i x (loc (off S))
  have n := vnn i x p.n
  have w := vnn i x s.V
  have d : 0< v4 i x f.Δ := by have := f.vΔ i x;omega
  have h₁ := (Fourth47.a4 i x p.α).mul (f.vR i x d)
  have h₂ := (Fourth47.a4 i x (delta S)).mul (v.vnr i x d)
  let z := min (v4 i x p.α+v4 i x (loc (highPlaneSites S))) (v4 i x (delta S)+(1-v4 i x p.n))
  have h : At4 i x (loc (highPlaneSites S)*s.V) z := by
    rw [s.mvr]
    exact (h₁.weaken (min_le_left _ _)).add (h₂.weaken (min_le_right _ _))
  have t := h (mul_ne_zero (loc_nonzero _) s.vn)
  rw [vmul i x (loc_nonzero _) s.vn] at t
  unfold z at t
  omega

noncomputable def g1 := loc (low D)*f.E*p.α+loc (off S)*(D.gj 2*(p.n*loc (low D))).derivative*s.V
theorem gn : v.G=p.n*s.g1 := by rw [G,s.vw,g1];ring

include b in
theorem evg : delta S∣f.E*s.V*v.G := by
  let i := algebraMap K (AlgebraicClosure K)
  apply at4_dvd47 i (delta_nonzero S)
  intro x nz
  have gn := right_ne_zero_of_mul nz
  rw [vmul i x (mul_ne_zero f.en s.vn) gn,vmul i x f.en s.vn]
  by_cases sm : v4 i x p.n+v4 i x s.V< v4 i x (delta S)
  · have j := s.vv i x sm
    have d := vdvd i x (mul_ne_zero (mul_ne_zero f.en p.an) gn) (show delta S∣f.E*p.α*v.G from ⟨_,b.ak⟩)
    rw [vmul i x (mul_ne_zero f.en p.an) gn,vmul i x f.en p.an] at d
    omega
  · have k := vdvd i x gn (show p.n∣v.G from ⟨_,s.gn⟩)
    have := vnn i x f.E
    omega

noncomputable def lp (p : Cool f) := loc (low D)^2*f.E^3*loc (off S)^2*f.Δ*p.c
include s in
theorem cexist : ∃ C1 : K[X], f.E*b.W=p.n*C1 ∧ s.V*f.E*v.G=delta S*(C1+lp p) := by
  obtain ⟨R1,h⟩ := s.evg b
  have gw := b.gw
  rw [s.vw] at gw
  refine ⟨R1+lp p,?_,?_⟩
  · apply mul_left_cancel₀ (delta_nonzero S)
    unfold lp
    linear_combination -f.E*gw+p.n*h-
      delta S*p.n*loc (low D)^2*f.E^3*loc (off S)^2*f.Δ*p.c*CharTwo.two_eq_zero (R:=K[X])
  · rw [add_assoc,CharTwo.add_self_eq_zero,add_zero,←h,mul_comm s.V f.E]

end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftCoeff47

-- Source unit FourthShiftCoeffForm47.lean
section UnitOfFourthShiftCoeffForm47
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
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable (s : Root v) (b : Bridge v)

structure Small (s : Root v) (b : Bridge v) where
  C1 : K[X]
  Z1 : K[X]
  cw : f.E*b.W=p.n*C1
  cq : s.V*f.E*v.G=delta S*(C1+lp p)
  gz : f.E*s.g1=f.Δ*Z1
  zd : Z1^2=(D.gj 2*f.E*loc (low D)*loc (off S)*C1).derivative

set_option maxHeartbeats 260000 in
theorem sqeg (C1 : K[X]) (cw : f.E*b.W=p.n*C1) : (f.E*s.g1)^2=delta S*(D.gj 2*f.E*loc (low D)*loc (off S)*C1).derivative := by
    have d := b.squareW
    rw [s.gn,mul_pow] at d
    have aux : p.n^2*(D.gj 2*f.E*loc (low D)*loc (off S)*C1)=
       f.E^2*(D.gj 2*(p.n*loc (low D))*(loc (off S)*b.W)) := by
      linear_combination -p.n*D.gj 2*f.E*loc (low D)*loc (off S)*cw
    have h := congrArg derivative aux
    rw [derivative_mul,derivative_square,zero_mul,zero_add,derivative_mul (f:=f.E^2),
        derivative_square,zero_mul,zero_add] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 p.nn)
    linear_combination f.E^2*d-delta S*h
set_option maxHeartbeats 260000 in
theorem small : Nonempty (Small s b) := by
  obtain ⟨C1,cw,cq⟩ := s.cexist b
  have e := s.sqeg b C1 cw
  have dv : f.Δ∣f.E*s.g1 := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
    rw [f.dd,e]
    exact dvd_mul_right _ _
  obtain ⟨Z1,gz⟩ := dv
  rw [gz,mul_pow,f.dd] at e
  exact ⟨⟨C1,Z1,cw,cq,gz,mul_left_cancel₀ (delta_nonzero S) e⟩⟩

namespace Small
variable {s : Root v} {b : Bridge v} (h : Small s b)

theorem aZ : f.E^2*loc (low D)*p.α + f.E*loc (off S)*b.H^2*s.V=f.Δ*h.Z1 := by
  rw [←h.gz,g1,b.HH];ring

theorem nVZ : p.n*s.V*h.Z1=f.Δ*(h.C1+lp p) := by
  apply mul_left_cancel₀ f.dn
  have u := h.cq
  rw [s.gn,←f.dd] at u
  linear_combination u-p.n*s.V*h.gz

theorem nUC : (f.E*b.U)^2=(f.E*p.n*loc (off S)*h.C1).derivative := by
  have d : f.E*p.n*loc (off S)*h.C1=f.E^2*(loc (off S)*b.W) := by
    linear_combination -f.E*loc (off S)*h.cw
  rw [d,derivative_mul,derivative_square,zero_mul,zero_add,←b.UU,mul_pow]

end Small
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftCoeffForm47

-- Source unit FourthShiftHigh47.lean
section UnitOfFourthShiftHigh47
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
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable (s : Root v)
noncomputable def F := C f.μ*(f.E*loc (low D)*loc (off S)*s.ρ)
noncomputable def T (f : Twin S) := f.E*loc (low D)*loc (off S)^2*f.Δ*f.B
noncomputable def a (f : Twin S) := C f.μ*D.gj 2*f.E

theorem vnz : p.n*s.V^2=f.E*f.Δ*loc (low D)*loc (off S)*f.Z0 := by
  apply mul_left_cancel₀ p.nn
  have ws := v.ws
  rw [s.vw,«Y»,mul_pow] at ws
  linear_combination ws

theorem zraw : ∃ ZZ : K[X], ZZ^2=s.F+Ndom*s.V^4 := by
  apply Exists.imp (fun _ x => Eq.symm x)
  apply (derivative_eq_zero_iff_sq _).mp
  rw [F,map_add,derivative_mul,derivative_C,zero_mul,zero_add,s.dv,
      derivative_mul,f.md,derivative_fourth,mul_zero,add_zero,CharTwo.add_self_eq_zero]

theorem ac : p.α^4*s.F=a f*Ndom*s.V^4+C f.μ*(delta S*T f)^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 p.nn)
  have e := p.fnorm s.ρ s.pf
  have y := congrArg (fun x : K[X] => x^2) s.vnz
  rw [mul_pow,←pow_mul] at y
  unfold F a T
  rw [loc_split S]
  linear_combination C f.μ*(f.E*loc (low D)*loc (off S))*e-
    C f.μ*D.gj 2*f.E*loc (low D)*loc (off S)*loc (highPlaneSites S)*y

theorem high (ZZ : K[X]) (zs : ZZ^2=s.F+Ndom*s.V^4) :
    p.α^2*ZZ+Ndom*p.β^2*s.V^2=C f.γ*delta S*T f := by
  apply sq_inj47
  rw [add_pow_char _ _ 2,mul_pow,zs,mul_pow (C f.γ*delta S),mul_pow (C f.γ),←map_pow,f.mg]
  have h := s.ac
  unfold a at h
  linear_combination h+Ndom*s.V^4*p.a4+
      ((Ndom*p.β^2*s.V^2)^2+Ndom*s.V^4*C f.μ*D.gj 2*f.E)*CharTwo.two_eq_zero (R:=K[X])

include p in
theorem derivT : a f*(T f).derivative=C f.μ*(f.E^2*p.α^2+p.β^4*T f) := by
  have h : (a f*T f).derivative=C f.μ*f.E^2*p.α^2 := by
    rw [show a f*T f=C f.μ*(f.E*loc (off S))^2*(D.gj 2*f.Δ*loc (low D)*f.B) by unfold a T;ring,
      derivative_mul,derivative_mul,derivative_C,derivative_square,mul_zero,zero_mul,zero_add,zero_mul,zero_add,
      ←p.hh,H]
    ring
  have d : (a f).derivative=C f.μ*p.β^4 := by
    rw [a,mul_assoc,derivative_mul,derivative_C,zero_mul,zero_add,←f.js,p.jj,←pow_mul]
  rw [derivative_mul,d] at h
  linear_combination h-C f.μ*p.β^4*T f*CharTwo.two_eq_zero (R:=K[X])

theorem zh (ZZ : K[X]) (high : p.α^2*ZZ+Ndom*p.β^2*s.V^2=C f.γ*delta S*T f) :
   a f*ZZ.derivative=C f.μ*(C f.γ*f.E^2*delta S+p.β^4*ZZ+p.β^2*p.α^2*s.V^2) := by
  have g := congrArg derivative high
  rw [derivative_add,derivative_mul,derivative_square,zero_mul,zero_add,
     derivative_mul (f:=Ndom*p.β^2),derivative_mul (f:=Ndom),derivative_square,f.md,mul_zero,add_zero,
     derivative_square,mul_zero,add_zero,derivative_mul (g:=T f),derivative_mul (g:=delta S),derivative_C,
     zero_mul,←f.dd,derivative_square,mul_zero,zero_add,zero_mul,zero_add,f.dd] at g
  apply mul_left_cancel₀ (pow_ne_zero 2 p.an)
  have aa : p.α^4=a f+Ndom*p.β^4 := p.a4
  linear_combination a f*g+C f.γ*delta S*(derivT (p:=p))-C f.μ*p.β^4*high-
    C f.μ*p.β^2*s.V^2*aa-
    C f.μ*p.β^2*s.V^2*a f*CharTwo.two_eq_zero (R:=K[X])
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftHigh47

-- Source unit FourthShiftJetHigh47.lean
section UnitOfFourthShiftJetHigh47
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
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable (s : Root v)
structure Jet (s : Root v) where
  ZZ : K[X]
  Rr : K[X]
  J : K[X]
  θ : K
  ht : (C θ)^2=C f.γ
  zs : ZZ^2=s.F+Ndom*s.V^4
  zd : ZZ.derivative=C f.μ*J^2
  zr : ZZ=Rr^2+Ndom*J^2

theorem jet : Nonempty (Jet s) := by
  let θ := (frobeniusEquiv K 2).symm f.γ
  have ht : (C θ)^2=C (R:=K) f.γ := by rw [←map_pow,show θ^2=f.γ from frobeniusEquiv_symm_pow_p _ _ _]
  obtain ⟨ZZ,zs⟩ := s.zraw
  have zf : (C f.μ⁻¹*ZZ.derivative).derivative=0 := by
    rw [derivative_mul,derivative_C,derivative_twice_zero,mul_zero,zero_mul,zero_add]
  obtain ⟨J,hj⟩ := (derivative_eq_zero_iff_sq _).mp zf
  have zd : ZZ.derivative=C f.μ*J^2 := by rw [←hj,←mul_assoc,←map_mul,mul_inv_cancel₀ f.mn,map_one,one_mul]
  have zf : (ZZ+Ndom*J^2).derivative=0 := by
    rw [derivative_add,zd,derivative_mul,f.md,derivative_square,mul_zero,add_zero,CharTwo.add_self_eq_zero]
  obtain ⟨Rr,r⟩ := (derivative_eq_zero_iff_sq _).mp zf
  refine ⟨⟨ZZ,Rr,J,θ,ht,zs,zd,?_⟩⟩
  rw [←r,add_assoc,CharTwo.add_self_eq_zero,add_zero]

namespace Jet
variable {s : Root v} (j : Jet s)
theorem top : p.α^2*j.ZZ+Ndom*p.β^2*s.V^2=C f.γ*delta S*T f :=
    s.high j.ZZ j.zs

theorem adr :
  a f*j.J^2=C f.γ*f.E^2*delta S+p.β^4*j.ZZ+p.β^2*p.α^2*s.V^2 := by
  have h := s.zh j.ZZ j.top
  rw [j.zd,mul_left_comm] at h
  exact mul_left_cancel₀ (C_ne_zero.mpr f.mn) h

theorem delta_repr :
   C j.θ*f.E*f.Δ=p.β^2*j.Rr+p.β*p.α*s.V+p.α^2*j.J := by
  apply sq_inj47
  have h := j.adr
  rw [j.zr] at h
  rw [mul_pow,mul_pow,j.ht,f.dd,add_pow_char _ _ 2,add_pow_char _ _ 2]
  have aa : p.α^4=a f+Ndom*p.β^4 := p.a4
  linear_combination -h-j.J^2*aa-
    (p.β^4*j.Rr^2+p.β^2*p.α^2*s.V^2+Ndom*p.β^4*j.J^2)*CharTwo.two_eq_zero (R:=K[X])

theorem form :
    (p.α*j.Rr)^2+Ndom*(p.α*j.J+p.β*s.V)^2=C f.γ*delta S*T f := by
  rw [add_pow_char _ _ 2,←j.top,j.zr];ring

theorem q_dvd : f.Δ∣p.α*j.J+p.β*s.V := by
  have h := congrArg derivative j.form
  rw [derivative_add,derivative_square,zero_add,derivative_mul,f.md,
     derivative_square,mul_zero,add_zero,derivative_mul (g:=T f),
     derivative_mul (g:=delta S),derivative_C,zero_mul,←f.dd,derivative_square,mul_zero,zero_add,
     zero_mul,zero_add] at h
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
  refine ⟨C f.μ⁻¹*C f.γ*(T f).derivative,?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr f.mn)
  rw [h,show C f.μ*(f.Δ^2*(C f.μ⁻¹*C f.γ*(T f).derivative))=
    C f.μ*C f.μ⁻¹*(C f.γ*f.Δ^2*(T f).derivative) by ring,←map_mul,mul_inv_cancel₀ f.mn,map_one,one_mul]

end Jet
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftJetHigh47

-- Source unit FourthShiftLowJetForm47.lean
section UnitOfFourthShiftLowJetForm47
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
namespace Twin.Cool.Link.Root.Jet
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable {s : Root v} (j : Jet s)
structure Low (j : Jet s) where
  m : K[X]
  m0 : K[X]
  u : K[X]
  t : K[X]
  y : K[X]
  mm : Ndom=m0+m^4
  md : m.derivative.natDegree≤0
  m0d : m0.natDegree<4
  al : p.α=u+m*p.β
  rt : j.Rr=t+m*s.V+m^2*j.J
  qy : p.α*j.J+p.β*s.V=f.Δ*y

theorem ready : Nonempty (Low j) := by
  obtain ⟨m0,m,_,m0d,md,mm⟩ := native_locator_power_split 2 (by decide)
  obtain ⟨y,e⟩ := j.q_dvd
  exact ⟨⟨m,m0,p.α-m*p.β,j.Rr-m^2*j.J-m*s.V,y,mm,md,m0d,by ring,by ring,e⟩⟩

namespace Low
variable {j : Jet s} (r : Low j)

theorem lowA : a f=r.u^4+r.m0*p.β^4 := by
  have aa : p.α^4=a f+Ndom*p.β^4 := p.a4
  rw [r.al,r.mm,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow] at aa
  linear_combination -aa-r.m0*p.β^4*CharTwo.two_eq_zero (R:=K[X])

theorem lowF : s.F=r.t^4+r.m0*s.V^4+r.m0^2*j.J^4 := by
  have e := j.zs
  rw [j.zr,r.rt,r.mm,add_pow_char _ _ 2,add_pow_char _ _ 2,add_pow_char _ _ 2,
      add_pow_char _ _ 2] at e
  linear_combination -e+(r.m^8*j.J^4-r.m0*s.V^4+r.t^2*r.m^2*s.V^2+r.m^4*j.J^4*r.m0)*CharTwo.two_eq_zero (R:=K[X])

theorem lowDelta :
   C j.θ*f.E*f.Δ=p.β^2*r.t+p.β*r.u*s.V+r.u^2*j.J := by
  have h := j.delta_repr
  rw [r.al,r.rt,add_pow_char _ _ 2] at h
  linear_combination h+(r.m*p.β^2*s.V+r.m^2*p.β^2*j.J)*CharTwo.two_eq_zero (R:=K[X])

theorem lowAS :
  p.α^2*(r.t^2+r.m0*j.J^2)+(r.m^2*r.u^2+r.m0*p.β^2)*s.V^2=
    C f.γ*delta S*loc (off S)*
        (p.n*p.α*s.V + f.E*loc (low D)*loc (off S)^2*f.Δ^3*p.c) := by
  have h := j.form
  rw [r.rt,r.mm,add_pow_char _ _ 2,mul_pow,add_pow_char _ _ 2,add_pow_char _ _ 2] at h
  have g : p.α^2=r.u^2+r.m^2*p.β^2 := by rw [r.al,add_pow_char _ _ 2,mul_pow]
  have v0 := v.wa
  rw [s.vw,←f.dd] at v0
  unfold T at h
  linear_combination h-r.m^2*s.V^2*g-C f.γ*delta S*loc (off S)*v0-
    (p.α^2*r.m^4*j.J^2+r.m^4*p.β^2*s.V^2+
       C f.γ*delta S*loc (off S)*f.E*loc (low D)*loc (off S)^2*f.Δ^3*p.c)*CharTwo.two_eq_zero (R:=K[X])

end Low
end Twin.Cool.Link.Root.Jet

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftLowJetForm47

-- Source unit FourthShiftPolar47.lean
section UnitOfFourthShiftPolar47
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
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable (s : Root v)
noncomputable def polar := (loc (low D)*f.E*loc (off S)*p.α*s.V).derivative
noncomputable def stag (f : Twin S) (p : Cool f) (r : K[X]) :=
  p.α^2*loc (low D)^2*f.E^2*(D.Pj 1).comp (X^2)+p.n^2*(Ndom*f.E*p.α*r).derivative

theorem pp :
   loc (highPlaneSites S)^2*p.n^2*s.polar=delta S*stag f p v.r := by
  have g := v.mt
  rw [s.vw,show p.n*loc (low D)*f.E*loc (off S)*p.α*(p.n*s.V)=
     p.n^2*(loc (low D)*f.E*loc (off S)*p.α*s.V) by ring,
     derivative_mul,derivative_square,zero_mul,zero_add] at g
  rw [show Ndom^2=(loc (low D)*loc (off S)*loc (highPlaneSites S))^2 by rw [←loc_split S]] at g
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (loc_nonzero (low D)) (loc_nonzero (off S))))
  unfold polar stag
  linear_combination g

variable {F : Type*} [Field F] (i : K →+* F) (x : F)

theorem alphap :
    v4 i x f.Δ+v4 i x (loc (low D))+v4 i x f.E≤ v4 i x p.n+2*v4 i x p.α := by
  have a : f.Δ*loc (low D)*f.E ∣ p.n*p.α^2 := by
    have q := p.qh
    unfold Q at q
    rw [←q,f.qd]
    exact ⟨f.q1,by ring⟩
  have h := vdvd i x (mul_ne_zero p.nn (pow_ne_zero 2 p.an)) a
  rw [vmul i x (mul_ne_zero f.dn (loc_nonzero _)) f.en,vmul i x f.dn (loc_nonzero _),
     vmul i x p.nn (pow_ne_zero _ p.an),vpow i x p.an] at h
  omega

theorem rpbound (rn : v.r≠0) :
    v4 i x f.Δ+v4 i x (loc (low D))+v4 i x f.E≤ v4 i x p.n+2*v4 i x v.r := by
  have dv : f.Δ∣f.r := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
    rw [f.dd,f.r2,(native_Wronskians S).2.2]
    exact dvd_mul_right _ _
  have g : f.Δ*loc (low D)*f.E ∣ p.n*v.r^2 := by
    rw [←v.rs]
    exact mul_dvd_mul_right (mul_dvd_mul_right dv _) _
  have h := vdvd i x (mul_ne_zero p.nn (pow_ne_zero 2 rn)) g
  rw [vmul i x (mul_ne_zero f.dn (loc_nonzero _)) f.en,vmul i x f.dn (loc_nonzero _),
     vmul i x p.nn (pow_ne_zero _ rn),vpow i x rn] at h
  omega

theorem devEven (P : K[X]) : v4 i x P.derivative%2=0 := by
  obtain ⟨B,h⟩ := (derivative_eq_zero_iff_sq _).mp (derivative_twice_zero P)
  by_cases z : B=0
  · rw [h,z];simp [v4,mult]
  rw [h,vpow i x z];omega

theorem stag_v :
    At4 i x (stag f p v.r)
      (v4 i x f.Δ-v4 i x p.n+(v4 i x (loc (low D))+v4 i x f.E)) := by
  have g := alphap (p:=p) i x
  have n := vnn i x p.n
  have l := vnn i x (loc (low D))
  have o := vnn i x (loc (off S))
  have u := vnn i x (loc (highPlaneSites S))
  have t := vsplit i x S
  have e := vnn i x f.E
  unfold stag
  apply At4.add
  · exact (((((Fourth47.a4 i x _).pow 2).mul ((Fourth47.a4 i x _).pow 2)).mul
      ((Fourth47.a4 i x _).pow 2)).mul (a40 i x _)).weaken (by omega)
  · by_cases rn : v.r=0
    · intro nz;exfalso;apply nz;rw [rn,mul_zero,map_zero,mul_zero]
    have r := rpbound (v:=v) i x rn
    have a := ((((Fourth47.a4 i x Ndom).mul (Fourth47.a4 i x f.E)).mul
      (Fourth47.a4 i x p.α)).mul (Fourth47.a4 i x v.r)).deriv
    have k : At4 i x (Ndom*f.E*p.α*v.r).derivative
        (v4 i x f.Δ-3*v4 i x p.n+(v4 i x (loc (low D))+v4 i x f.E)) := by
      intro nz
      have := a nz
      have := devEven i x (Ndom*f.E*p.α*v.r)
      rcases lt_trichotomy (v4 i x p.α) (v4 i x v.r) with lt|eq|gt
      · omega
      · have q : 2*v4 i x p.α≤ v4 i x (Ndom*f.E*p.α*v.r).derivative := by omega
        omega
      · omega
    exact (((Fourth47.a4 i x p.n).pow 2).mul k).weaken (by omega)

theorem polar_v (nz : s.polar≠0) :
   3*v4 i x f.Δ+(v4 i x (loc (low D))+v4 i x f.E) ≤
     3*v4 i x p.n+2*v4 i x (loc (highPlaneSites S))+v4 i x s.polar := by
  have h := (Fourth47.a4 i x (delta S)).mul (stag_v (v:=v) i x)
  rw [←s.pp] at h
  have a := h (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (loc_nonzero _)) (pow_ne_zero _ p.nn)) nz)
  rw [vmul i x (mul_ne_zero (pow_ne_zero _ (loc_nonzero _)) (pow_ne_zero _ p.nn)) nz,
      vmul i x (pow_ne_zero _ (loc_nonzero _)) (pow_ne_zero _ p.nn),
      vpow i x (loc_nonzero _),vpow i x p.nn,f.vΔ] at a
  omega
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftPolar47

-- Source unit FourthShiftPolarDegree47.lean
section UnitOfFourthShiftPolarDegree47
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
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable (s : Root v)
variable {F : Type*} [Field F] (i : K →+* F) (x : F)

theorem v4g (a b : K[X]) (an : a≠0) :
   min (v4 i x a) (v4 i x b) ≤ v4 i x (EuclideanDomain.gcd a b) := by
  have n : EuclideanDomain.gcd a b≠0 := fun h => an (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  have h : At4 i x (EuclideanDomain.gcd a b) (min (v4 i x a) (v4 i x b)) := by
    rw [EuclideanDomain.gcd_eq_gcd_ab]
    apply At4.add
    · exact ((Fourth47.a4 i x a).mul (a40 i x _)).weaken (by omega)
    · exact ((Fourth47.a4 i x b).mul (a40 i x _)).weaken (by omega)
  exact h n

theorem pmark (nz : s.polar≠0) :
   3*v4 i x f.Δ ≤ 3*v4 i x (EuclideanDomain.gcd f.Δ p.n)+
     2*(if x∈marked47 i D then 1 else 0)+v4 i x s.polar := by
  have y := vnn i x s.polar
  have r := v4g i x f.Δ p.n f.dn
  by_cases h : v4 i x f.Δ≤ v4 i x p.n
  · split <;> omega
  have d : 0< v4 i x (delta S) := by have := vnn i x p.n;rw [f.vΔ];omega
  have g := s.polar_v i x nz
  have n := vsplit i x S
  have l := vnn i x (loc (low D))
  have o := vnn i x (loc (off S))
  have e := vnn i x f.E
  have m := vnode i x
  by_cases p1 : 0< v4 i x (loc (highPlaneSites S))
  · obtain ⟨rn,r1⟩ := dR_mul i x S d
    have r0 := f.vR i x (by rw [f.vΔ] at d;omega) rn
    have an := vnn i x (D.gj 2)
    have pa := vparity i x S d
    rw [ite_eq_left (marked_site i x (by omega) (by omega) (by omega))]
    omega
  · split <;> omega

theorem polarBound :
   s.polar.natDegree≤(loc (low D)).natDegree+f.E.natDegree+(loc (off S)).natDegree+
      p.α.natDegree+s.V.natDegree := by
  unfold polar
  refine (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (natDegree_mul_le.trans ?_))
  refine Nat.add_le_add (natDegree_mul_le.trans ?_) le_rfl
  refine Nat.add_le_add (natDegree_mul_le.trans ?_) le_rfl
  exact Nat.add_le_add natDegree_mul_le le_rfl

theorem polarGlobal [IsAlgClosed F] (i : K →+* F) (nz : s.polar≠0) :
   3*f.Δ.natDegree ≤ 3*(EuclideanDomain.gcd f.Δ p.n).natDegree+2*(tags47 D).card+
     ((loc (low D)).natDegree+f.E.natDegree+(loc (off S)).natDegree+p.α.natDegree+s.V.natDegree) := by
  let G := (f.Δ.map i).roots.toFinset
  have e := Finset.sum_le_sum (s:=G) (fun x _ => s.pmark i x nz)
  rw [←Finset.mul_sum,vFull i f.Δ G (by exact Finset.Subset.refl _),Finset.sum_add_distrib,
      Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at e
  have hi : (∑ x∈G,if x∈marked47 i D then (1:ℤ) else 0)≤(tags47 D).card := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact Int.ofNat_le.mpr ((Finset.card_le_card (show G.filter (fun x => x∈marked47 i D) ⊆ marked47 i D from
      fun _ h => (Finset.mem_filter.mp h).2)).trans Finset.card_image_le)
  have := vSum i s.polar G
  have := vSum i (EuclideanDomain.gcd f.Δ p.n) G
  have := s.polarBound
  omega
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftPolarDegree47

-- Source unit FourthShiftRatio47.lean
section UnitOfFourthShiftRatio47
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
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable (s : Root v)
noncomputable def ga (p : Cool f) := EuclideanDomain.gcd f.Δ p.n
noncomputable def rootCut (p : Cool f) (W : K[X]) :=
  (D.gj 2*loc (low D)*loc (off S)*W*p.c).derivative

theorem gan : ga p≠0 := fun h => f.dn (EuclideanDomain.gcd_eq_zero_iff.mp h).1

theorem normB : ∃ B0 : K[X], B0≠0 ∧ ga p*s.V^2=f.Δ*B0 := by
  have d : f.Δ∣ga p*s.V^2 := by
    rw [ga,EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm p.n, s.vnz]
    apply dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
  obtain ⟨B,h⟩ := d
  exact ⟨B,right_ne_zero_of_mul (show f.Δ*B≠0 by rw [←h];exact mul_ne_zero gan (pow_ne_zero _ s.vn)),h⟩

theorem root_cut_shift (B0 : K[X]) (rel : ga p*s.V^2=f.Δ*B0) :
    B0^2*rootCut p f.Δ=s.V^2*rootCut p (ga p*B0) := by
  have e : B0^2*(D.gj 2*loc (low D)*loc (off S)*f.Δ*p.c)=
      s.V^2*(D.gj 2*loc (low D)*loc (off S)*(ga p*B0)*p.c) := by
    linear_combination -D.gj 2*loc (low D)*loc (off S)*p.c*B0*rel
  have h := congrArg derivative e
  rw [derivative_mul,derivative_square,zero_mul,zero_add,derivative_mul (f:=s.V^2),
      derivative_square,zero_mul,zero_add] at h
  exact h

theorem root_cut_eq (flat : s.polar=0) :
    p.α*s.g1=delta S*loc (low D)*f.E*loc (off S)^2*rootCut p f.Δ := by
  have g : (p.n*loc (low D)*f.E*loc (off S)*p.α*v.w).derivative=0 := by
    rw [s.vw,show p.n*loc (low D)*f.E*loc (off S)*p.α*(p.n*s.V)=
     p.n^2*(loc (low D)*f.E*loc (off S)*p.α*s.V) by ring,derivative_mul,derivative_square,
     zero_mul,zero_add,←polar,flat,mul_zero]
  have h := v.aG
  rw [g,mul_zero,zero_add,s.gn] at h
  apply mul_left_cancel₀ (mul_ne_zero p.nn f.en)
  unfold rootCut
  linear_combination h

theorem root_cut_nz (B0 : K[X]) (bn : B0≠0)
    (tiny : (ga p).natDegree+B0.natDegree+(loc (low D)).natDegree+(loc (off S)).natDegree+
      p.c.natDegree < (denominator (D.gj 2)).natDegree) :
    rootCut p (ga p*B0)≠0 := by
  intro z
  unfold rootCut at z
  rw [show D.gj 2*loc (low D)*loc (off S)*(ga p*B0)*p.c =
    D.gj 2*(loc (low D)*loc (off S)*ga p*B0*p.c) by ring] at z
  have g := core47_div z
  have g0 := core47_nonzero D.g2_ne_zero
  have l := mul_ne_zero (loc_nonzero (low D)) (loc_nonzero (off S))
  have b := mul_ne_zero l (gan (p:=p))
  have d := mul_ne_zero b bn
  have a := natDegree_le_of_dvd g (mul_ne_zero g0 (mul_ne_zero d p.cn))
  rw [natDegree_mul g0 (mul_ne_zero d p.cn),natDegree_mul d p.cn,natDegree_mul b bn,
    natDegree_mul l gan,natDegree_mul (loc_nonzero _) (loc_nonzero _)] at a
  have := deggcd47 _ D.g2_ne_zero
  omega
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftRatio47
