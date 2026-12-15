import ProximityPrize.SubmissionBinaryLower.GroupOfFourthShiftRatio47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47

-- Source unit FourthShiftRatioPolar47.lean
section UnitOfFourthShiftRatioPolar47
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
set_option maxHeartbeats 450000
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable (s : Root v)
theorem top_shift :
   loc (low D)*f.E*loc (off S)*p.α^5*s.V+Ndom*f.E*D.gj 2*s.polar=
     (loc (low D)*f.E*loc (off S))^2*delta S*
       (p.α^2*(D.Pj 2).comp (X^2)+(D.gj 2*p.α*v.r).derivative) := by
  let W := loc (low D)*f.E*loc (off S)
  have e : Ndom*f.E*D.gj 2*(W*p.α*s.V) =
      W^2*(p.α^2*(D.gj 2*S.R)+f.Δ^2*(D.gj 2*p.α*v.r)) := by
    rw [loc_split S,f.dd]
    unfold W
    linear_combination (loc (low D)*f.E*loc (off S))^2*D.gj 2*p.α*s.mvr
  have t := congrArg derivative e
  rw [derivative_mul,p.mea,derivative_mul (f:=W^2),derivative_square,zero_mul,zero_add,
    derivative_add,derivative_mul (f:=p.α^2),derivative_square,zero_mul,zero_add,
    derivative_mul (f:=f.Δ^2),derivative_square,zero_mul,zero_add,syzygy_derivative,f.dd] at t
  change W*p.α^5*s.V+Ndom*f.E*D.gj 2*(W*p.α*s.V).derivative=_
  unfold W delta at *
  linear_combination t

theorem top_zero (flat : s.polar=0) :
   p.α^5*s.V=loc (low D)*f.E*loc (off S)*delta S*
       (p.α^2*(D.Pj 2).comp (X^2)+(D.gj 2*p.α*v.r).derivative) := by
  have h := s.top_shift
  rw [flat,mul_zero,add_zero] at h
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (loc_nonzero (low D)) f.en) (loc_nonzero (off S)))
  linear_combination h

variable {F : Type*} [Field F] (i : K →+* F) (x : F)
theorem thickV (thin : v4 i x s.V< v4 i x p.α) :
   2*v4 i x f.Δ≤ v4 i x s.V+v4 i x (loc (highPlaneSites S)) := by
  have w := vnn i x s.V
  have z := vnn i x (loc (highPlaneSites S))
  by_cases d : 0< v4 i x f.Δ
  case neg => omega
  have h₁ := (Fourth47.a4 i x p.α).mul (f.vR i x d)
  have h₂ := (Fourth47.a4 i x (delta S)).mul (a40 i x v.r)
  have h : At4 i x (loc (highPlaneSites S)*s.V)
     (min (v4 i x p.α+v4 i x (loc (highPlaneSites S))) (v4 i x (delta S)+0)) := by
    rw [s.mvr]
    exact (h₁.weaken (min_le_left _ _)).add (h₂.weaken (min_le_right _ _))
  have v0 := h (mul_ne_zero (loc_nonzero _) s.vn)
  rw [vmul i x (loc_nonzero _) s.vn,f.vΔ] at v0
  omega

theorem thinV (flat : s.polar=0) (sm : 2*v4 i x s.V< v4 i x f.Δ) :
    v4 i x p.α≤ v4 i x s.V ∧ v4 i x p.n≤ v4 i x f.E+1 := by
  have w := vnn i x s.V
  have z := vsplit i x S
  have m := vnode i x
  have l := vnn i x (loc (low D))
  have o := vnn i x (loc (off S))
  have a : v4 i x p.α≤ v4 i x s.V := by
    by_contra! h
    have := s.thickV i x h
    omega
  refine ⟨a,?_⟩
  have r : p.α*(loc (low D)*f.E*p.α) =
    delta S*loc (low D)*f.E*loc (off S)^2*rootCut p f.Δ+
    p.α*(loc (off S)*(D.gj 2*(p.n*loc (low D))).derivative*s.V) := by
    rw [←s.root_cut_eq flat,g1,←mul_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have h₁ := (((((Fourth47.a4 i x (delta S)).mul (Fourth47.a4 i x (loc (low D)))).mul
    (Fourth47.a4 i x f.E)).mul (a40 i x (loc (off S)^2))).mul (a40 i x (rootCut p f.Δ)))
  have h₂ := (Fourth47.a4 i x p.α).mul (((a40 i x (loc (off S))).mul ((a40 i x (D.gj 2)).mul
    ((Fourth47.a4 i x p.n).mul (Fourth47.a4 i x (loc (low D))))).deriv).mul (Fourth47.a4 i x s.V))
  have h := (h₁.weaken (min_le_left _ _)).add (h₂.weaken (min_le_right _ _))
  rw [←r] at h
  have k := h (mul_ne_zero p.an (mul_ne_zero (mul_ne_zero (loc_nonzero _) f.en) p.an))
  rw [vmul i x p.an (mul_ne_zero (mul_ne_zero (loc_nonzero _) f.en) p.an),
      vmul i x (mul_ne_zero (loc_nonzero _) f.en) p.an,vmul i x (loc_nonzero _) f.en,f.vΔ] at k
  omega

theorem divV (flat : s.polar=0) : f.Δ∣s.V^2 := by
  let i := algebraMap K (AlgebraicClosure K)
  apply at4_dvd47 i f.dn
  intro x _
  rw [vpow i x s.vn]
  norm_num
  by_contra! h
  obtain ⟨a,n⟩ := s.thinV i x flat h
  have l := vnn i x (loc (low D))
  have r : At4 i x v.r (v4 i x p.α) := by
    intro rn
    have k := rpbound (v:=v) i x rn
    omega
  have h₁ := ((Fourth47.a4 i x p.α).pow 2).mul (a40 i x ((D.Pj 2).comp (X^2)))
  have h₂ := (((a40 i x (D.gj 2)).mul (Fourth47.a4 i x p.α)).mul r).deriv
  have b := (h₁.weaken (min_le_left _ _)).add (h₂.weaken (min_le_right _ _))
  have g := ((a40 i x (loc (low D)*f.E*loc (off S))).mul (Fourth47.a4 i x (delta S))).mul b
  rw [←s.top_zero flat] at g
  have u := g (mul_ne_zero (pow_ne_zero _ p.an) s.vn)
  rw [vmul i x (pow_ne_zero _ p.an) s.vn,vpow i x p.an,f.vΔ] at u
  omega

end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftRatioPolar47

-- Source unit FourthShiftWeights47.lean
section UnitOfFourthShiftWeights47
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
theorem boundPhi (S : KerD45Syzygy D) :
  (ph S).natDegree ≤ cost D + 4*((delta S).natDegree+wY+over47 S) := by
  obtain ⟨da,db,dc⟩ := degABC D
  have r : S.R.natDegree≤(delta S).natDegree+wY+over47 S := by unfold over47;omega
  unfold ph polyF
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_pow];omega
  · have h := natDegree_mul_le (p:=D.gj 1) (q:=(delta S)^2)
    rw [natDegree_pow] at h
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow];omega
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_pow];omega

theorem boundRho :
  3*(loc (highPlaneSites S)).natDegree+s.ρ.natDegree ≤ cost D + 4*((delta S).natDegree+wY+over47 S) := by
  have rn : s.ρ ≠0 := by
    intro rn
    have d := s.dv
    rw [rn,mul_zero,map_zero] at d
    exact pow_ne_zero _ s.vn d.symm
  have h := boundPhi S
  rw [s.pf,natDegree_mul (pow_ne_zero _ (loc_nonzero _)) rn,natDegree_pow] at h
  exact h

theorem boundV :
    4*(s.V.natDegree+(loc (off S)).natDegree)+2097176+16*D.n3 ≤
       9*cost D+12*(loc (low D)).natDegree+f.E.natDegree := by
  have h := s.boundRho
  norm_num [wY] at h
  have d : 4*s.V.natDegree ≤ f.E.natDegree+(loc (low D)).natDegree+
        (loc (off S)).natDegree+s.ρ.natDegree := by
    rw [←natDegree_pow,←s.dv]
    exact (prodD47 _ _).trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl)
  have ss := f.cap.syz
  have l : (loc (low D)).natDegree+(loc (off S)).natDegree+(loc (highPlaneSites S)).natDegree=2097152 :=
    by rw [loc_deg,loc_deg,loc_deg];exact loc_sum S
  omega

theorem boundA :
   p.α.natDegree=524288+p.β.natDegree ∧
   4*p.β.natDegree≤(D.gj 2).natDegree+f.E.natDegree := by
  have d := prodD47 (D.gj 2) f.E
  rw [←f.js,p.jj,natDegree_pow,natDegree_pow] at d
  have g := f.deg_Q f.gn
  have m := congrArg natDegree p.qh
  have n := congrArg natDegree p.gj
  have qn : f.Q≠0 := mul_ne_zero f.qn (loc_nonzero _)
  rw [natDegree_mul qn f.en,natDegree_mul p.nn (pow_ne_zero _ p.an),natDegree_pow] at m
  rw [natDegree_mul f.gn f.en,natDegree_mul p.nn (pow_ne_zero _ p.bn),natDegree_pow] at n
  omega
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftWeights47

-- Source unit FourthShiftRatioHalf47.lean
section UnitOfFourthShiftRatioHalf47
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
set_option maxHeartbeats 320000
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable (s : Root v)
variable {F : Type*} [Field F] (i : K →+* F) (x : F)


theorem halfV (flat : s.polar=0) : ∃ B0 : K[X], B0≠0 ∧ s.V^2=f.Δ*B0 := by
  obtain ⟨B,h⟩ := s.divV flat
  exact ⟨B,right_ne_zero_of_mul (show f.Δ*B≠0 by rw [←h];exact pow_ne_zero _ s.vn),h⟩

theorem root_cut_half (B0 : K[X]) (rel : s.V^2=f.Δ*B0) :
    B0^2*rootCut p f.Δ=s.V^2*rootCut p (B0) := by
  have e : B0^2*(D.gj 2*loc (low D)*loc (off S)*f.Δ*p.c)=
      s.V^2*(D.gj 2*loc (low D)*loc (off S)*(B0)*p.c) := by
    linear_combination -D.gj 2*loc (low D)*loc (off S)*p.c*B0*rel
  have h := congrArg derivative e
  rw [derivative_mul,derivative_square,zero_mul,zero_add,derivative_mul (f:=s.V^2),
      derivative_square,zero_mul,zero_add] at h
  exact h

theorem root_cut_half_nz (B0 : K[X]) (bn : B0≠0)
    (tiny : B0.natDegree+(loc (low D)).natDegree+(loc (off S)).natDegree+
      p.c.natDegree < (denominator (D.gj 2)).natDegree) :
    rootCut p (B0)≠0 := by
  intro z
  unfold rootCut at z
  rw [show D.gj 2*loc (low D)*loc (off S)*(B0)*p.c =
    D.gj 2*(loc (low D)*loc (off S)*B0*p.c) by ring] at z
  have g := core47_div z
  have g0 := core47_nonzero D.g2_ne_zero
  have l := mul_ne_zero (loc_nonzero (low D)) (loc_nonzero (off S))
  have b := l
  have d := mul_ne_zero b bn
  have a := natDegree_le_of_dvd g (mul_ne_zero g0 (mul_ne_zero d p.cn))
  rw [natDegree_mul g0 (mul_ne_zero d p.cn),natDegree_mul d p.cn,natDegree_mul b bn,
    natDegree_mul (loc_nonzero _) (loc_nonzero _)] at a
  have := deggcd47 _ D.g2_ne_zero
  omega
theorem half_v (flat : s.polar=0) (B0 : K[X]) (bn : B0≠0) (rel : s.V^2=f.Δ*B0)
    (fn : rootCut p (B0) ≠0) :
    v4 i x p.α ≤ v4 i x s.V+v4 i x (loc (low D))+v4 i x f.E+2*v4 i x (loc (off S))+
       v4 i x (rootCut p (B0)) := by
  have e := vnn i x f.E
  have l := vnn i x (loc (low D))
  have o := vnn i x (loc (off S))
  have f0 := vnn i x (rootCut p (B0))
  by_cases w : v4 i x s.V< v4 i x p.α
  case neg => omega
  have bl := s.thickV i x w
  have v0 := vnn i x s.V
  have z := vsplit i x S
  have m := vnode i x
  have g : v4 i x f.Δ≤ v4 i x s.V := by omega
  have degree := congrArg (v4 i x) rel
  rw [vpow i x s.vn,vmul i x f.dn bn] at degree
  have eq := s.root_cut_half B0 rel
  have fn0 := right_ne_zero_of_mul (show B0^2*rootCut p f.Δ ≠0 by rw [eq];exact mul_ne_zero (pow_ne_zero _ s.vn) fn)
  have der := congrArg (v4 i x) eq
  rw [vmul i x (pow_ne_zero _ bn) fn0,vpow i x bn,vmul i x (pow_ne_zero _ s.vn) fn,vpow i x s.vn] at der
  have lb := mul_ne_zero (delta_nonzero S) (loc_nonzero (low D))
  have eb := mul_ne_zero lb f.en
  have ub := mul_ne_zero eb (pow_ne_zero 2 (loc_nonzero (off S)))
  have vg : At4 i x s.g1 (v4 i x s.V) := by
    unfold g1
    exact (((a40 i x _).mul (Fourth47.a4 i x p.α)).weaken (by omega)).add
      (((a40 i x _).mul (Fourth47.a4 i x s.V)).weaken (by omega))
  have vv := (Fourth47.a4 i x p.α).mul vg
  rw [s.root_cut_eq flat] at vv
  have relation := vv (mul_ne_zero ub fn0)
  rw [vmul i x ub fn0,vmul i x eb (pow_ne_zero _ (loc_nonzero _)),vmul i x lb f.en,
     vmul i x (delta_nonzero S) (loc_nonzero _),vpow i x (loc_nonzero _),f.vΔ] at relation
  omega

theorem half_global (flat : s.polar=0) (B0 : K[X]) (bn : B0≠0) (rel : s.V^2=f.Δ*B0)
    (fn : rootCut p (B0) ≠0) :
    p.α.natDegree+f.Δ.natDegree ≤ 3*s.V.natDegree+2*(loc (low D)).natDegree+f.E.natDegree+
      3*(loc (off S)).natDegree+(D.gj 2).natDegree+p.c.natDegree := by
  let i := algebraMap K (AlgebraicClosure K)
  let G := (p.α.map i).roots.toFinset
  have sum := Finset.sum_le_sum (s:=G) (fun x _ => s.half_v i x flat B0 bn rel fn)
  rw [vFull i p.α G (by exact Finset.Subset.refl _),Finset.sum_add_distrib,
      Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at sum
  have hV := vSum i s.V G
  have hL := vSum i (loc (low D)) G
  have hE := vSum i f.E G
  have hO := vSum i (loc (off S)) G
  have hf := vSum i (rootCut p (B0)) G
  have d : (rootCut p (B0)).natDegree ≤ (D.gj 2).natDegree+(loc (low D)).natDegree+
      (loc (off S)).natDegree + B0.natDegree +p.c.natDegree := by
    unfold rootCut
    refine (prodD47 _ _).trans (Nat.add_le_add (natDegree_mul_le.trans ?_) le_rfl)
    exact Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl
  have h := congrArg natDegree rel
  rw [natDegree_pow,natDegree_mul f.dn bn] at h
  omega
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftRatioHalf47

-- Source unit FourthShiftRatioCaps47.lean
section UnitOfFourthShiftRatioCaps47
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
set_option maxHeartbeats 320000
namespace Twin
variable {S : KerD45Syzygy D} (f : Twin S)

theorem off_bound : (loc (off S)).natDegree ≤ f.E.natDegree := by
  let i := algebraMap K (AlgebraicClosure K)
  apply natDegree_le_of_dvd _ f.en
  apply at4_dvd47 i (loc_nonzero _)
  intro x _
  by_cases u : 0< v4 i x (loc (off S))
  case neg => have := vnn i x f.E;omega
  have o := voff i x S u
  by_contra! h
  have e := f.ve_bound i x
  have a : v4 i x (D.gj 2)=0 := by have := vnn i x (D.gj 2);omega
  have l := congrArg (v4 i x) f.Hsq
  have nn := mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero
  have al := mul_ne_zero nn f.en
  have n : f.H^2 + Ndom*f.J^2 ≠0 := f.Hsq ▸ al
  have b : At4 i x f.H 1 := by
    exact (((a4 i x (loc (off S))).pow 2).mul (a40 i x _)).weaken (by omega)
  have c : At4 i x (Ndom*f.J^2) 1 :=
    ((a4 i x Ndom).mul (a40 i x _)).weaken (by omega)
  have r := (((b.pow 2).weaken (by norm_num : (1:ℤ) ≤ (2:ℕ)*(1:ℤ))).add c) n
  rw [vmul i x nn f.en,vmul i x (C_ne_zero.mpr f.mn) D.g2_ne_zero,vconst] at l
  omega

namespace Cool.Link.Root
variable {f : Twin S} {p : Cool f} {v : Link p}
variable (s : Root v)
theorem boundNZ :
    p.n.natDegree+2*s.V.natDegree=f.E.natDegree+f.Δ.natDegree+
      (loc (low D)).natDegree+(loc (off S)).natDegree+f.Z0.natDegree := by
  have h := congrArg natDegree s.vnz
  have d := mul_ne_zero f.en f.dn
  have l := mul_ne_zero d (loc_nonzero (low D))
  rw [natDegree_mul p.nn (pow_ne_zero _ s.vn),natDegree_pow,
      natDegree_mul (mul_ne_zero l (loc_nonzero _)) f.zn,natDegree_mul l (loc_nonzero _),
      natDegree_mul d (loc_nonzero _),natDegree_mul f.en f.dn] at h
  exact h

theorem boundMV :
    (loc (highPlaneSites S)).natDegree+s.V.natDegree ≤
       max (p.α.natDegree+S.R.natDegree) ((delta S).natDegree+v.r.natDegree) := by
  rw [←natDegree_mul (loc_nonzero _) s.vn,s.mvr]
  exact (natDegree_add_le _ _).trans (max_le_max natDegree_mul_le natDegree_mul_le)

theorem boundPr : 4*v.r.natDegree≤2097152+f.E.natDegree+(D.gj 0).natDegree := by
  have dm : Ndom.natDegree=2097152 := by
    rw [loc_split S,natDegree_mul (mul_ne_zero (loc_nonzero _) (loc_nonzero _)) (loc_nonzero _),
        natDegree_mul (loc_nonzero _) (loc_nonzero _),loc_deg,loc_deg,loc_deg]
    exact loc_sum S
  rw [←natDegree_pow,←v.mec,←dm]
  exact (prodD47 _ _).trans (Nat.add_le_add natDegree_mul_le le_rfl)

theorem boundFirst (flat : s.polar=0) :
    2*p.α.natDegree+(loc (low D)).natDegree+f.E.natDegree ≤
       max ((delta S).natDegree+2*(loc (low D)).natDegree+3*(loc (off S)).natDegree+
        f.E.natDegree+(D.gj 2).natDegree+f.Δ.natDegree+p.c.natDegree)
        (p.α.natDegree+(loc (off S)).natDegree+(D.gj 2).natDegree+
          p.n.natDegree+(loc (low D)).natDegree+s.V.natDegree) := by
  have r : p.α*(loc (low D)*f.E*p.α) =
    delta S*loc (low D)*f.E*loc (off S)^2*rootCut p f.Δ+
    p.α*(loc (off S)*(D.gj 2*(p.n*loc (low D))).derivative*s.V) := by
    rw [←s.root_cut_eq flat,g1,←mul_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have k := natDegree_add_le (delta S*loc (low D)*f.E*loc (off S)^2*rootCut p f.Δ)
    (p.α*(loc (off S)*(D.gj 2*(p.n*loc (low D))).derivative*s.V))
  rw [←r,natDegree_mul p.an (mul_ne_zero (mul_ne_zero (loc_nonzero _) f.en) p.an),
      natDegree_mul (mul_ne_zero (loc_nonzero _) f.en) p.an,natDegree_mul (loc_nonzero _) f.en,
      show p.α.natDegree+((loc (low D)).natDegree+f.E.natDegree+p.α.natDegree)=
        2*p.α.natDegree+(loc (low D)).natDegree+f.E.natDegree by ring] at k
  refine k.trans (max_le_max ?_ ?_)
  · have d : (rootCut p f.Δ).natDegree ≤ (D.gj 2).natDegree+(loc (low D)).natDegree+
        (loc (off S)).natDegree + f.Δ.natDegree +p.c.natDegree := by
      unfold rootCut
      refine (prodD47 _ _).trans (Nat.add_le_add (natDegree_mul_le.trans ?_) le_rfl)
      exact Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl
    have q := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
       (Nat.add_le_add (le_refl (delta S).natDegree) (le_refl (loc (low D)).natDegree))
       (le_refl f.E.natDegree)) (le_refl ((loc (off S))^2).natDegree)) d
    refine natDegree_mul_le.trans ((Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)) le_rfl)) le_rfl).trans ?_)
    rw [natDegree_pow]
    omega
  · have d : (D.gj 2*(p.n*loc (low D))).derivative.natDegree ≤
        (D.gj 2).natDegree+(p.n.natDegree+(loc (low D)).natDegree) :=
      (prodD47 _ _).trans (Nat.add_le_add le_rfl natDegree_mul_le)
    exact natDegree_mul_le.trans ((Nat.add_le_add le_rfl (natDegree_mul_le.trans
      (Nat.add_le_add natDegree_mul_le le_rfl))).trans (by omega))

end Cool.Link.Root
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftRatioCaps47

-- Source unit FourthShiftRatioEnd47.lean
section UnitOfFourthShiftRatioEnd47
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
set_option maxHeartbeats 560000
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable (s : Root v)
theorem boundVisible (unpaid : ¬ FourthRow47 D) (B0 : K[X]) (bn : B0≠0)
    (rel : s.V^2=f.Δ*B0) :
    B0.natDegree+(loc (low D)).natDegree+(loc (off S)).natDegree+
      p.c.natDegree < (denominator (D.gj 2)).natDegree := by
  obtain ⟨den,_,e,l,w,t,_,_,_⟩ := f.guard47 unpaid
  have d := congrArg natDegree rel
  rw [natDegree_pow,natDegree_mul f.dn bn] at d
  have hz := s.boundNZ
  have k := f.zd
  have c := f.cd
  rw [p.cc,natDegree_pow] at c
  have h := f.cap.syz
  have sh := f.cap.short
  have high := f.cap.high
  have sl := f.slack
  have a := (degABC D).1
  linarith only [den,e,l,w,t,d,hz,k,c,h,sh,high,sl,a,show 0≤ p.n.natDegree from Nat.zero_le _]

theorem polarized (unpaid : ¬ FourthRow47 D) : s.polar≠0 := by
  intro flat
  obtain ⟨B0,bn,rel⟩ := s.halfV flat
  have d := s.half_global flat B0 bn rel (root_cut_half_nz _ bn (s.boundVisible unpaid _ bn rel))
  obtain ⟨_,_,e,l,w,t,_,_,_⟩ := f.guard47 unpaid
  obtain ⟨a,_,dc⟩ := degABC D
  have r : S.R.natDegree ≤ (delta S).natDegree+wY+over47 S := by unfold over47;omega
  norm_num [wY] at r dc
  have hz := s.boundNZ
  have k := f.zd
  have c := f.cd
  rw [p.cc,natDegree_pow] at c
  have h := f.cap.syz
  have sh := f.cap.short
  have high := f.cap.high
  have sl := f.slack
  have ode := f.off_bound
  have ld : (loc (low D)).natDegree+(loc (off S)).natDegree+(loc (highPlaneSites S)).natDegree=2097152 :=
    by rw [loc_deg,loc_deg,loc_deg];exact loc_sum S
  have dd : (delta S).natDegree=2*f.Δ.natDegree := by rw [←f.dd,natDegree_pow]
  have aa := (boundA (p:=p)).1
  have vv := s.boundV
  have m := s.boundMV
  have pr := boundPr (v:=v)
  have f1 := le_max_iff.mp (s.boundFirst flat)
  have f2 := le_max_iff.mp m
  have V : s.V.natDegree+(loc (off S)).natDegree ≤ 151000 := by
    linarith only [vv,e,l,sh,high, Nat.zero_le D.n3]
  have C : p.c.natDegree ≤ 1221 := by
    linarith only [a,c,h,e,sl,sh,high,Nat.zero_le (loc (low D)).natDegree,Nat.zero_le D.n3]
  have K0 : f.Z0.natDegree+2*(loc (off S)).natDegree ≤ 150714 := by
    linarith only [k,h,sh,high, Nat.zero_le (loc (low D)).natDegree,Nat.zero_le D.n3]
  have B : f.Δ.natDegree+p.β.natDegree ≤ 236000 := by
    linarith only [d,V,C,aa,a,l,e,t]
  have g : p.α.natDegree+f.E.natDegree ≤ (loc (off S)).natDegree+(D.gj 2).natDegree+
      p.n.natDegree+s.V.natDegree := by
    rcases f1 with h1|h1
    · linarith only [h1,aa,dd,B,l,ode,e,t,a,C,Nat.zero_le p.β.natDegree]
    · linarith only [h1]
  have gv : 130000+p.β.natDegree ≤ s.V.natDegree := by
    linarith only [g,hz,K0,d,aa,a,t,C,l,e,ode]
  rcases f2 with m1 | m2
  · linarith only [m1,gv,r,h,l,ode,e,t,ld,aa,Nat.zero_le D.n3,Nat.zero_le (loc (off S)).natDegree]
  · linarith only [m2,gv,ld,dc,dd,pr,e,t,l,ode,B,Nat.zero_le p.β.natDegree]
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftRatioEnd47

-- Source unit FourthShiftPrimal47.lean
section UnitOfFourthShiftPrimal47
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
set_option maxHeartbeats 480000
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} (v : Link p)
structure Primal (v : Link p) where
  rc : K[X]
  rs : rc^2=(f.E*D.gj 0).derivative
  c4 : v.r^4=C f.μ*D.gj 0*f.E+Ndom*rc^2

theorem primal : Nonempty (Primal v) := by
  obtain ⟨rc,rs⟩ := (derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (f.E*D.gj 0))
  refine ⟨⟨rc,rs.symm,?_⟩⟩
  rw [←v.mec,mul_assoc Ndom f.E,derivative_mul,f.md,rs]
  ring

namespace Primal
variable {v : Link p} (z : Primal v)

theorem wr :
   C f.γ*f.E*f.p=p.α^2*z.rc+p.β^2*v.r^2 := by
  have x : (C f.μ*f.E)^2*(D.gj 2*D.gj 0)=(p.α^2*v.r^2)^2+
      Ndom*(p.α^2*z.rc+p.β^2*v.r^2)^2+(Ndom*p.β^2*z.rc)^2 := by
    rw [add_pow_char _ _ 2]
    have h : p.α^4+Ndom*p.β^4=C f.μ*D.gj 2*f.E := by
      rw [p.a4,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have t : v.r^4+Ndom*z.rc^2=C f.μ*D.gj 0*f.E := by
      rw [z.c4,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    linear_combination -(v.r^4+Ndom*z.rc^2)*h-C f.μ*D.gj 2*f.E*t
  have dx := congrArg derivative x
  rw [derivative_mul,derivative_square,zero_mul,zero_add,←f.p2,derivative_add,derivative_add,
     derivative_square,zero_add,derivative_square,add_zero,derivative_mul,f.md,
     derivative_square,mul_zero,add_zero] at dx
  apply sq_inj47
  apply mul_left_cancel₀ (C_ne_zero.mpr f.mn)
  rw [mul_pow,mul_pow,←map_pow,f.mg]
  linear_combination dx

theorem det :
   C f.γ*f.E*f.Δ*Ndom*loc (off S)*p.c =
     loc (low D)*(p.α^2*z.rc+p.β^2*v.r^2)+C f.γ*p.n*p.α*v.r := by
  rw [←z.wr]
  apply sq_inj47
  have qh := p.qh
  unfold Q at qh
  rw [loc_split S,add_pow_char _ _ 2]
  have ck := f.ck
  rw [←f.dd,p.cc] at ck
  linear_combination -(C f.γ*f.E*loc (low D))^2*ck+
    C f.γ^2*f.r*loc (low D)*f.E*qh+C f.γ^2*p.n*p.α^2*v.rs
end Primal
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftPrimal47

-- Source unit FourthShiftPrimalT47.lean
section UnitOfFourthShiftPrimalT47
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
set_option maxHeartbeats 540000
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable (s : Root v)
theorem mf :
   Ndom^3*s.F=C f.μ*f.E*(loc (low D)*loc (off S))^4*ph S := by
   rw [F,s.pf,loc_split S]
   ring
theorem mv :
   Ndom*s.V=loc (low D)*loc (off S)*(p.α*S.R+delta S*v.r) := by
  rw [loc_split S,mul_assoc (loc (low D)*loc (off S)),s.mvr]

variable {s : Root v} (j : Jet s) (z : Primal v)

theorem Primal.form_aux :
   Ndom*(Ndom*j.ZZ)^2 = (loc (low D)*loc (off S))^4*
      (Ndom*(p.β^4*S.R^4+z.rc^2*(delta S)^4)+C f.μ*f.E*D.gj 1*(S.R*delta S)^2) := by
  rw [mul_pow,j.zs]
  have h := congrArg (fun x : K[X] => x^4) s.mv
  change (Ndom*s.V)^4=(_*(p.α*S.R+delta S*v.r))^4 at h
  rw [mul_pow,mul_pow,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow p.α,mul_pow (delta S)] at h
  change _=_*(p.α^4*S.R^4+(delta S)^4*v.r^4) at h
  rw [p.a4,z.c4] at h
  have g := s.mf
  unfold ph polyF at g
  linear_combination h+g+(loc (low D)*loc (off S))^4*C f.μ*f.E*
    (D.gj 2*S.R^4+D.gj 0*(delta S)^4)*CharTwo.two_eq_zero (R:=K[X])

theorem Primal.form :
  Ndom*j.ZZ = loc (low D)*loc (off S)^2*
    (loc (low D)*(p.β^2*S.R^2+z.rc*(delta S)^2)+C f.γ*p.n*delta S*S.R) := by
  apply sq_inj47
  apply mul_left_cancel₀ ndomN
  have bm : D.gj 1*loc (low D)^2*f.E=Ndom*p.n^2 := by rw [f.mm,p.m2,mul_assoc]
  rw [mul_pow (loc (low D)*loc (off S)^2),add_pow_char _ _ 2,mul_pow (loc (low D)) (_+_),add_pow_char _ _ 2,
      mul_pow (C f.γ*p.n*delta S),mul_pow (C f.γ*p.n),mul_pow (C f.γ),←map_pow,f.mg]
  linear_combination z.form_aux j+
    C f.μ*(loc (low D)*delta S*S.R)^2*loc (off S)^4*bm

theorem Primal.form_d :
   C f.μ*j.Rr^2 = delta S*(C f.γ*loc (off S)^2*(p.n*loc (low D)*S.R).derivative+
       (loc (low D)*loc (off S))^2*delta S*z.rc.derivative) := by
   have e : Ndom*j.Rr^2+(Ndom*j.J)^2 =
       (loc (low D)*loc (off S)*p.β*S.R)^2+
       (loc (low D)*loc (off S)*delta S)^2*z.rc+
       C f.γ*(loc (off S)*f.Δ)^2*(p.n*loc (low D)*S.R) := by
     have g := z.form j
     rw [j.zr] at g
     rw [mul_pow (loc (off S)) f.Δ,f.dd]
     linear_combination g
   have t := congrArg derivative e
   rw [derivative_add,derivative_square,add_zero,derivative_mul,derivative_square,mul_zero,
       add_zero,f.md,derivative_add,derivative_add,derivative_square,zero_add,
       derivative_mul (f:=(loc (low D)*loc (off S)*delta S)^2),derivative_square,zero_mul,zero_add,
       derivative_mul (f:=C f.γ*(loc (off S)*f.Δ)^2),derivative_mul (f:=C f.γ),
       derivative_C,derivative_square,mul_zero,zero_mul,zero_add,zero_mul,zero_add,
       mul_pow (loc (off S)) f.Δ, f.dd] at t
   linear_combination t

end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftPrimalT47

-- Source unit FourthShiftPrimalTForm47.lean
section UnitOfFourthShiftPrimalTForm47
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
set_option maxHeartbeats 450000
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable {s : Root v} (j : Jet s) (z : Primal v) (b : Bridge v)
theorem unitGamma (f : Twin S) : IsUnit (C f.γ) :=
  Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (C_ne_zero.mp f.γn))

include z in
theorem Primal.quot : f.Δ∣j.Rr := by
   apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
   rw [f.dd]
   apply (IsUnit.dvd_mul_left ((unitGamma f).pow 2)).mp
   rw [←map_pow,f.mg,z.form_d j]
   exact dvd_mul_right _ _

theorem Jet.div (t : K[X]) (rt : j.Rr=f.Δ*t) :
    C f.γ*D.gj 2*f.E*t^2 = p.α^2*T f+Ndom*f.E^2 := by
  obtain ⟨y,qy⟩ := j.q_dvd
  have eq : C j.θ*f.E=p.β^2*t+p.α*y := by
    apply mul_right_cancel₀ f.dn
    have d := j.delta_repr
    rw [rt] at d
    linear_combination d+p.α*qy
  have zz : (p.α*t)^2+Ndom*y^2=C f.γ*T f := by
    apply mul_left_cancel₀ (delta_nonzero S)
    have h := j.form
    rw [rt,qy,←f.dd] at h
    rw [←f.dd]
    linear_combination h
  have q := congrArg (fun x : K[X] => x^2) eq
  rw [mul_pow,j.ht,add_pow_char _ _ 2] at q
  apply mul_left_cancel₀ f.γn
  have g : C f.γ*C f.γ=C f.μ := by rw [←pow_two,←map_pow,f.mg]
  linear_combination p.α^2*zz-Ndom*q-t^2*p.a4+D.gj 2*f.E*t^2*g-
       (Ndom*(p.α*y)^2+Ndom*(p.β^2*t)^2)*CharTwo.two_eq_zero (R:=K[X])

include z in
theorem Primal.qhdr (t : K[X]) (rt : j.Rr=f.Δ*t) :
   delta S∣C f.γ*D.gj 2*t^2+loc (off S)^2*b.H^2*S.R := by
   have e : D.gj 2*(p.n*loc (low D)*S.R).derivative =
     b.H^2*S.R + p.n*loc (low D)*delta S*(D.Pj 2).comp (X^2) := by
      have a := syzygy_derivative S 2
      rw [derivative_mul] at a
      rw [b.HH,mul_comm p.n,derivative_mul,derivative_mul (f:=D.gj 2)]
      unfold delta
      linear_combination loc (low D)*p.n*a-
        loc (low D)*p.n*(D.gj 2).derivative*S.R*CharTwo.two_eq_zero (R:=K[X])
   have d := z.form_d j
   rw [rt,mul_pow,f.dd,mul_left_comm (C f.μ) (delta S)] at d
   have d0 := mul_left_cancel₀ (delta_nonzero S) d
   apply (IsUnit.dvd_mul_left (unitGamma f)).mp
   refine ⟨C f.γ*loc (off S)^2*p.n*loc (low D)*(D.Pj 2).comp (X^2)+
      (loc (low D)*loc (off S))^2*D.gj 2*z.rc.derivative,?_⟩
   have g : C f.γ*C f.γ=C f.μ := by rw [←pow_two,←map_pow,f.mg]
   linear_combination D.gj 2*d0+D.gj 2*t^2*g+C f.γ*loc (off S)^2*e+
      C f.γ*loc (off S)^2*b.H^2*S.R*CharTwo.two_eq_zero (R:=K[X])

include z j in
theorem Primal.yield :
   delta S∣Ndom*f.E^2+f.E*loc (off S)^2*b.H^2*S.R+p.α^2*T f := by
   obtain ⟨t,rt⟩ := z.quot j
   obtain ⟨W,hw⟩ := z.qhdr j b _ rt
   refine ⟨f.E*W,?_⟩
   linear_combination f.E*hw-j.div _ rt
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftPrimalTForm47

-- Source unit FourthShiftPrimalPolar47.lean
section UnitOfFourthShiftPrimalPolar47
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
set_option maxHeartbeats 420000
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable (s : Root v)
theorem polarStage :
   Ndom^2*p.n^2*s.polar=delta S*(loc (low D)*loc (off S))^2*
      (p.α^2*f.E^2*loc (low D)^2*(D.Pj 1).comp (X^2)+p.n^2*(Ndom*f.E*p.α*v.r).derivative) := by
  have e := s.pp
  unfold stag at e
  rw [loc_split S] at e ⊢
  linear_combination (loc (low D)*loc (off S))^2 * e

namespace Small
variable {s : Root v} {b : Bridge v} (h : Small s b)
include h in
theorem polarB :
   delta S*b.U^2=p.n^2*s.polar+
     delta S*(f.E*loc (low D)*loc (off S))^2*(p.n*loc (off S)*f.Δ*p.c).derivative := by
  have e : delta S*(f.E*p.n*loc (off S)*h.C1) =
     (p.n*f.E)^2*(loc (low D)*f.E*loc (off S)*p.α*s.V)+
     (p.n*f.E*loc (off S)*b.H*s.V)^2+
     (f.Δ*f.E^2*loc (low D)*loc (off S))^2*(p.n*loc (off S)*f.Δ*p.c) := by
    have d := h.nVZ
    unfold lp at d
    rw [←f.dd]
    linear_combination -(f.Δ*f.E*p.n*loc (off S))*d-
      f.E*p.n^2*loc (off S)*s.V*h.aZ-f.Δ^3*f.E^4*p.n*loc (off S)^3*loc (low D)^2*p.c*CharTwo.two_eq_zero (R:=K[X])
  have de := congrArg derivative e
  rw [derivative_mul,←f.dd,derivative_square,zero_mul,zero_add,←h.nUC,derivative_add,derivative_add,
      derivative_square,add_zero,derivative_mul (f:=(p.n*f.E)^2),derivative_square,zero_mul,zero_add,
      derivative_mul (f:=(f.Δ*f.E^2*loc (low D)*loc (off S))^2),derivative_square,zero_mul,zero_add] at de
  apply mul_left_cancel₀ (pow_ne_zero 2 f.en)
  rw [←f.dd]
  unfold polar
  linear_combination de

include h in
theorem polarU :
  Ndom^2*b.U^2 = (loc (low D)*loc (off S))^2*
    (p.α^2*f.E^2*loc (low D)^2*(D.Pj 1).comp (X^2)+p.n^2*(Ndom*f.E*p.α*v.r).derivative+
      (f.E*Ndom)^2*(p.n*loc (off S)*f.Δ*p.c).derivative) := by
  apply mul_left_cancel₀ (delta_nonzero S)
  linear_combination Ndom^2*h.polarB+s.polarStage
end Small
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftPrimalPolar47

-- Source unit FourthShiftPrimalDer47.lean
section UnitOfFourthShiftPrimalDer47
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
set_option maxHeartbeats 440000
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable {s : Root v} {b : Bridge v} (h : Small s b) (z : Primal v)

theorem Primal.det_d :
   C f.γ*(f.E*Ndom)^2*(p.n*loc (off S)*f.Δ*p.c).derivative =
     p.α^2*(Ndom*f.E*p.n*loc (low D)*z.rc).derivative+
     (p.β*v.r)^2*(Ndom*f.E*p.n*loc (low D)).derivative+
     C f.γ*p.n^2*(Ndom*f.E*p.α*v.r).derivative := by
   have e : C f.γ*(f.E*Ndom)^2*(p.n*loc (off S)*f.Δ*p.c) =
     p.α^2*(Ndom*f.E*p.n*loc (low D)*z.rc)+
     (p.β*v.r)^2*(Ndom*f.E*p.n*loc (low D))+
     C f.γ*p.n^2*(Ndom*f.E*p.α*v.r) := by
     linear_combination Ndom*f.E*p.n*z.det
   have d := congrArg derivative e
   rw [derivative_mul,derivative_mul,derivative_C,derivative_square,mul_zero,zero_mul,zero_add,zero_mul,
     zero_add,derivative_add,derivative_add,derivative_mul (f:=p.α^2),derivative_square,
     zero_mul,zero_add,derivative_mul (f:=(p.β*v.r)^2),derivative_square,zero_mul,zero_add,
     derivative_mul (f:=C f.γ*p.n^2),derivative_mul (f:=C f.γ),derivative_C,derivative_square,
     mul_zero,zero_mul,zero_add,zero_mul,zero_add] at d
   exact d

theorem hE :
  C f.μ*f.E^2*b.H^2=p.α^4*(f.E*p.n*loc (low D)).derivative+
     p.β^4*(Ndom*f.E*p.n*loc (low D)).derivative := by
  have e : C f.μ*f.E^2*(D.gj 2*(p.n*loc (low D))) =
    p.α^4*(f.E*p.n*loc (low D))+p.β^4*(Ndom*f.E*p.n*loc (low D)) := by
    rw [p.a4]
    linear_combination -Ndom*f.E*p.n*loc (low D)*p.β^4*CharTwo.two_eq_zero (R:=K[X])
  have d := congrArg derivative e
  rw [derivative_mul,derivative_mul,derivative_C,derivative_square,mul_zero,zero_mul,zero_add,zero_mul,zero_add,
      ←b.HH,derivative_add,derivative_mul (f:=p.α^4),derivative_fourth,zero_mul,zero_add,
      derivative_mul (f:=p.β^4),derivative_fourth,zero_mul,zero_add] at d
  exact d

include h in
theorem Primal.Ur :
  C f.γ*Ndom^2*b.U^2 = (loc (low D)*loc (off S))^2*
    (p.α^2*(C f.γ*f.E^2*loc (low D)^2*(D.Pj 1).comp (X^2)+(Ndom*f.E*p.n*loc (low D)*z.rc).derivative)+
      (p.β*v.r)^2*(Ndom*f.E*p.n*loc (low D)).derivative) := by
  linear_combination C f.γ*h.polarU+(loc (low D)*loc (off S))^2*z.det_d+
     (loc (low D)*loc (off S))^2*C f.γ*p.n^2*(Ndom*f.E*p.α*v.r).derivative*
       CharTwo.two_eq_zero (R:=K[X])

include h z in
theorem Primal.hr (θ : K[X]) (ht : θ^2=C f.γ) :
   p.α∣Ndom*p.β*b.U+θ*f.E*loc (low D)*loc (off S)*b.H*v.r := by
   apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
   apply (IsUnit.dvd_mul_left (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (C_ne_zero.mp f.γn)))).mp
   refine ⟨(loc (low D)*loc (off S))^2*
       (p.β^2*(C f.γ*f.E^2*loc (low D)^2*(D.Pj 1).comp (X^2)+(Ndom*f.E*p.n*loc (low D)*z.rc).derivative)+
           p.α^2*v.r^2*(f.E*p.n*loc (low D)).derivative),?_⟩
   rw [add_pow_char _ _ 2,mul_pow (θ*f.E*loc (low D)*loc (off S)*b.H),
       mul_pow (θ*f.E*loc (low D)*loc (off S)),mul_pow (θ*f.E*loc (low D)),mul_pow (θ*f.E),mul_pow θ,ht]
   have gm : C f.γ*C f.γ=C f.μ := by rw [←pow_two,←map_pow,f.mg]
   linear_combination p.β^2*(z.Ur h)+(loc (low D)*loc (off S)*v.r)^2*(hE (b:=b))+
     (f.E*loc (low D)*loc (off S)*b.H*v.r)^2*gm+
     (loc (low D)*loc (off S)*v.r)^2*p.β^4*(Ndom*f.E*p.n*loc (low D)).derivative*
       CharTwo.two_eq_zero (R:=K[X])

end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftPrimalDer47

-- Source unit FourthShiftPrimalChi47.lean
section UnitOfFourthShiftPrimalChi47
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
set_option maxHeartbeats 540000
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable {s : Root v} {b : Bridge v} (h : Small s b) (y : b.Fuse)

noncomputable def chi := C y.θ*f.E*loc (low D)*y.g+loc (off S)*b.H*y.h

include h in
theorem h_cong : delta S∣f.E*(Ndom*y.h+C y.θ*y.g*b.H*loc (low D)*loc (off S)*S.R) := by
   obtain ⟨z⟩ := primal v
   obtain ⟨w,hw⟩ := z.hr h _ y.ht
   refine ⟨y.g*w,?_⟩
   apply mul_left_cancel₀ p.an
   linear_combination y.mh+
     y.g*delta S*hw

include h in
theorem h_chi :
    delta S∣Ndom*f.E*chi y+C y.θ*y.g*loc (low D)*p.α^2*T f := by
   obtain ⟨z⟩ := primal v
   obtain ⟨j⟩ := s.jet
   obtain ⟨w,hw⟩ := h_cong h y
   obtain ⟨u,hu⟩ := z.yield j b
   refine ⟨loc (off S)*b.H*w+C y.θ*y.g*loc (low D)*u,?_⟩
   unfold chi
   linear_combination loc (off S)*b.H*hw+C y.θ*y.g*loc (low D)*hu-
      loc (off S)^2*b.H^2*C y.θ*y.g*loc (low D)*f.E*S.R*CharTwo.two_eq_zero (R:=K[X])

include h in
theorem chi_dvd : delta S∣Ndom*f.E*p.n*chi y := by
  obtain ⟨w,hw⟩ := h_chi h y
  have q := p.qh
  unfold Q at q
  rw [f.qd] at q
  refine ⟨p.n*w+C y.θ*y.g*loc (low D)*f.q1*loc (low D)*f.E*
     (f.E*loc (low D)*loc (off S)^2*f.B),?_⟩
  unfold T at hw
  rw [←f.dd] at hw ⊢
  linear_combination p.n*hw+C y.θ*y.g*loc (low D)*f.E*loc (low D)*loc (off S)^2*f.Δ*f.B*q-
     C y.θ*y.g*loc (low D)*f.q1*loc (low D)*f.E*
       (f.E*loc (low D)*loc (off S)^2*f.B)*f.Δ^2*CharTwo.two_eq_zero (R:=K[X])

theorem chi_a :
   p.α*f.E*chi y = C y.θ*y.g*f.Δ*h.Z1 + y.g*loc (off S)*b.H*p.β*delta S*b.U := by
   have a : y.g*(C y.θ*f.E*b.H*s.V+p.β*delta S*b.U)=f.E*p.α*y.h := by
     apply mul_left_cancel₀ p.nn
     have g := y.lh
     rw [Bridge.Fdual,s.vw] at g
     linear_combination g
   unfold chi
   linear_combination C y.θ*y.g*h.aZ-loc (off S)*b.H*a
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftPrimalChi47

-- Source unit FourthShiftPrimalNode47.lean
section UnitOfFourthShiftPrimalNode47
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
set_option maxHeartbeats 440000
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable {s : Root v} {b : Bridge v} (h : Small s b) (y : b.Fuse)

noncomputable def nod (S : KerD45Syzygy D) := EuclideanDomain.gcd Ndom (delta S)
theorem nod_nz (S : KerD45Syzygy D) : nod S ≠ 0 :=
  fun eq => ndomN (EuclideanDomain.gcd_eq_zero_iff.mp eq).1

theorem nod_dvd {R : K[X]} (d : delta S∣Ndom*R) : delta S∣nod S*R := by
   rw [nod,EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm Ndom]
   exact dvd_add (dvd_mul_of_dvd_left d _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

theorem nod_v {F : Type*} [Field F] (i : K →+* F) (x : F) (S : KerD45Syzygy D) :
   v4 i x (nod S)≤ v4 i x (loc (low D))+v4 i x (loc (off S))+
       (if x∈marked47 i D then 1 else 0) := by
   have n := vdvd i x ndomN (show nod S∣Ndom from EuclideanDomain.gcd_dvd_left _ _)
   have m := vnode i x
   have h := vsplit i x S
   have l := vnn i x (loc (low D))
   have o := vnn i x (loc (off S))
   by_cases u : v4 i x (nod S)≤ v4 i x (loc (low D))+v4 i x (loc (off S))
   · split <;> omega
   have d := vdvd i x (delta_nonzero S) (show nod S∣delta S from EuclideanDomain.gcd_dvd_right _ _)
   obtain ⟨rn,r1⟩ := dR_mul i x S (by omega)
   have r0 := vparity i x S (by omega)
   have r : 1≤ v4 i x S.R := by
     obtain ⟨Δ,de⟩ := (derivative_eq_zero_iff_sq _).mp (derivative_comp_square S.p)
     have e : 0< v4 i x (delta S) := by omega
     have g : v4 i x (loc (highPlaneSites S))≤ v4 i x S.R := by
       obtain ⟨j,hj,hx⟩ := vloc i x (A:=highPlaneSites S) (by omega)
       rw [hx] at e ⊢
       have z := (vroot i _ (delta_nonzero S)).mp e
       rw [veval] at z
       have root := i.injective (z.trans (map_zero i).symm)
       have eq := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
       rw [KerD45Syzygy.isU0,U_eval] at eq
       unfold delta at root
       rw [eval_comp,eval_pow,eval_X] at root
       rw [root,zero_mul,zero_add] at eq
       have vo := (vroot i _ rn).mpr (by rw [veval,eq,map_zero])
       have vt := vsplit i (i (BinaryIRSProfile.domain j)) S
       have vl := vnn i (i (BinaryIRSProfile.domain j)) (loc (low D))
       have vu := vnn i (i (BinaryIRSProfile.domain j)) (loc (off S))
       have vm := vnode i (i (BinaryIRSProfile.domain j))
       omega
     omega
   have a := vnn i x (D.gj 2)
   rw [ite_eq_left (marked_site i x (by omega) (by omega) (by omega))]
   omega

theorem nod_degree (S : KerD45Syzygy D) :
   (nod S).natDegree ≤ (loc (low D)).natDegree+(loc (off S)).natDegree+(tags47 D).card := by
   let i := algebraMap K (AlgebraicClosure K)
   let G := ((nod S).map i).roots.toFinset
   have e := Finset.sum_le_sum (s:=G) (fun x _ => nod_v i x S)
   rw [vFull i (nod S) G (by exact Finset.Subset.refl _),Finset.sum_add_distrib,
      Finset.sum_add_distrib] at e
   have hi : (∑ x∈G,if x∈marked47 i D then 1 else 0 : ℤ)≤(tags47 D).card := by
     rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
     exact Int.ofNat_le.mpr ((Finset.card_le_card (show G.filter (fun x => x∈marked47 i D) ⊆ marked47 i D from
       fun _ h => (Finset.mem_filter.mp h).2)).trans Finset.card_image_le)
   have := vSum i (loc (low D)) G
   have := vSum i (loc (off S)) G
   omega

include h in
theorem pull_chi : delta S∣nod S*f.E*p.n*chi y := by
   rw [mul_assoc,mul_assoc]
   apply nod_dvd
   simpa only [mul_assoc] using chi_dvd h y

end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftPrimalNode47

-- Source unit FourthShiftPrimalScale47.lean
section UnitOfFourthShiftPrimalScale47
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
set_option maxHeartbeats 480000
namespace Twin.Cool.Link.Root
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable {s : Root v} {b : Bridge v} (h : Small s b) (y : b.Fuse)

theorem da : f.Δ∣p.n*p.α^2 := by
   rw [←p.qh,Q,f.qd]
   exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

theorem dr : f.Δ∣p.n*v.r^2 := by
   have dv : f.Δ∣f.r := by
     apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
     rw [f.dd,f.r2,(native_Wronskians S).2.2]
     exact dvd_mul_right _ _
   rw [←v.rs]
   exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv _) _

include h in
theorem du : f.Δ∣p.n*(Ndom*b.U)^2 := by
   obtain ⟨z⟩ := primal v
   apply (IsUnit.dvd_mul_left (unitGamma f)).mp
   rw [mul_pow,mul_left_comm (C f.γ) p.n]
   have g := z.Ur h
   rw [mul_assoc (C f.γ)] at g
   rw [g,mul_left_comm p.n, mul_add]
   apply dvd_mul_of_dvd_right
   apply dvd_add
   · rw [←mul_assoc]
     exact dvd_mul_of_dvd_left da _
   · rw [mul_pow,←mul_assoc p.n,mul_left_comm p.n]
     exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dr _) _

include h in
theorem du_nod : f.Δ∣p.n*(nod S*b.U)^2 := by
   rw [nod,EuclideanDomain.gcd_eq_gcd_ab,add_mul,add_pow_char _ _ 2,mul_add]
   apply dvd_add
   · rw [mul_right_comm Ndom,mul_pow,←mul_assoc]
     exact dvd_mul_of_dvd_left (du h) _
   · have dd : f.Δ∣delta S := by rw [←f.dd];exact dvd_pow_self _ (by decide)
     exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dd _) _) (by decide : 2≠0)) _

noncomputable def weight := nod S*y.g

structure Scale (h : Small s b) (y : b.Fuse) where
  l : K[X]
  z : K[X]
  ell : nod S*f.E*p.n*chi y=delta S*l
  zz : f.Δ*z=C y.θ*weight y*p.n*h.Z1
  al : p.α*l=z+weight y*p.n*loc (off S)*b.H*p.β*b.U

theorem scale : Nonempty (Scale h y) := by
  obtain ⟨l,ell⟩ := pull_chi h y
  let V := weight y*p.n*loc (off S)*b.H*p.β*b.U
  refine ⟨⟨l,p.α*l+V,ell,?_,?_⟩⟩
  · apply mul_left_cancel₀ f.dn
    rw [←f.dd] at ell
    unfold V weight
    have d := chi_a h y
    rw [←f.dd] at d
    linear_combination -p.α*ell+nod S*p.n*d+
      f.Δ^2*nod S*p.n*y.g*loc (off S)*b.H*p.β*b.U*CharTwo.two_eq_zero (R:=K[X])
  · rw [add_assoc,show weight y*p.n*loc (off S)*b.H*p.β*b.U=V from rfl,CharTwo.add_self_eq_zero,add_zero]
end Twin.Cool.Link.Root

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftPrimalScale47

-- Source unit FourthShiftPrimalPark47.lean
section UnitOfFourthShiftPrimalPark47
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
set_option maxHeartbeats 480000
namespace Twin.Cool.Link.Root.Scale
variable {S : KerD45Syzygy D} {f : Twin S} {p : Cool f} {v : Link p}
variable {s : Root v} {b : Bridge v} {h : Small s b} {y : b.Fuse} (w : Scale h y)

theorem dz : f.Δ∣p.n*w.z^2 := by
   obtain ⟨P,hP⟩ := da (p:=p)
   obtain ⟨B,hB⟩ := du_nod h
   refine ⟨P*w.l^2+B*(y.g*p.n*loc (off S)*b.H*p.β)^2,?_⟩
   have r : w.z=p.α*w.l+(nod S*b.U)*(y.g*p.n*loc (off S)*b.H*p.β) := by
     rw [w.al,weight]
     linear_combination -(nod S*y.g*p.n*loc (off S)*b.H*p.β*b.U)*CharTwo.two_eq_zero (R:=K[X])
   rw [r,add_pow_char _ _ 2]
   linear_combination w.l^2*hP+(y.g*p.n*loc (off S)*b.H*p.β)^2*hB

theorem dvz : f.Δ∣p.n*s.V*w.z := by
   obtain ⟨P,hP⟩ := w.dz
   apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
   refine ⟨P*f.E*loc (low D)*loc (off S)*f.Z0,?_⟩
   rw [show (p.n*s.V*w.z)^2=(p.n*s.V^2)*(p.n*w.z^2) by ring,s.vnz,hP]
   ring

theorem vz : s.V*w.z=C y.θ*weight y*(h.C1+lp p) := by
   apply mul_left_cancel₀ f.dn
   linear_combination s.V*w.zz+C y.θ*weight y*h.nVZ

structure Park (w : Scale h y) where
   P : K[X]
   Q : K[X]
   X0 : K[X]
   pp : p.n*w.z^2=f.Δ*P
   qq : C y.θ*weight y*p.n*h.C1=f.Δ*Q
   xx : p.n*s.V*w.z=f.Δ*X0
   qx : Q=X0+C y.θ*weight y*p.n*loc (low D)^2*f.E^3*loc (off S)^2*p.c

theorem park : Nonempty (Park w) := by
   obtain ⟨P,pp⟩ := w.dz
   obtain ⟨X0,xx⟩ := w.dvz
   refine ⟨⟨P,X0+C y.θ*weight y*p.n*loc (low D)^2*f.E^3*loc (off S)^2*p.c,
      X0,pp,?_,xx,rfl⟩⟩
   have e := w.vz
   unfold lp at e
   linear_combination xx-p.n*e-
      C y.θ*weight y*p.n*loc (low D)^2*f.E^3*loc (off S)^2*f.Δ*p.c*CharTwo.two_eq_zero (R:=K[X])

namespace Park
variable {w : Scale h y} (r : Park w)
noncomputable def tensor := C y.θ*weight y*loc (low D)*loc (off S)*r.P*r.Q

theorem cleared :
  delta S*(a f*r.tensor) = C f.μ*(C y.θ*weight y*p.n*w.z)^2*
     (D.gj 2*f.E*loc (low D)*loc (off S)*h.C1) := by
   unfold tensor a
   rw [←f.dd]
   linear_combination -(C f.μ*D.gj 2*f.E*loc (low D)*loc (off S)*C y.θ*weight y)*
      (f.Δ*r.P*r.qq+C y.θ*weight y*p.n*h.C1*r.pp)

theorem det : (a f*r.tensor).derivative=C f.μ*w.z^4 := by
  have g := congrArg derivative r.cleared
  rw [derivative_mul,←f.dd,derivative_square,zero_mul,zero_add,
    derivative_mul (f:=C f.μ*(C y.θ*weight y*p.n*w.z)^2),derivative_mul (f:=C f.μ),
    derivative_C,derivative_square,mul_zero,zero_mul,zero_add,zero_mul,zero_add,←h.zd] at g
  apply mul_left_cancel₀ (pow_ne_zero 2 f.dn)
  have e := congrArg (fun x : K[X] => x^2) w.zz
  rw [mul_pow,mul_pow] at e
  linear_combination g-C f.μ*w.z^2*e
end Park
end Twin.Cool.Link.Root.Scale

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthShiftPrimalPark47
