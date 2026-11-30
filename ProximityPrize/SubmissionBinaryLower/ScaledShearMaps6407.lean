import ProximityPrize.SubmissionBinaryLower.ScaledShearInverse6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousContact6407
set_option Elab.async false

-- merged module ScaledShearCofactor6407
section Merged_ScaledShearCofactor6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
open Polynomial B6401ContactKerD B6401QuotInterp B6407RectangularOrdinate
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

theorem support_clear_bound (w W D : ℕ) (hw : 1<w) (div : W/(w-1)≤D)
    (G : ContactPoly K) (wg : wdeg w G≤W) :
    ∀ k∈G.support,∀ j∈(G.coeff k).support,j+2*k≤2*D := by
  intro k _ j hj
  have h := (wdeg_le_iff _ _ _).mp wg k j _ 
    (leadingCoeff_ne_zero.mpr (mem_support_iff.mp hj))
  have e : (j+k)*(w-1)≤W := by
    rw [Nat.add_mul]
    have h' : j*(w-1)≤j*w := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  have d := ((Nat.le_div_iff_mul_le (by omega : 0<w-1)).mpr e).trans div
  omega

theorem inverse_slope (a : K[X]) (B : ℕ) (G : ContactPoly K) :
    (inverseCleared a B G).natDegree≤G.natDegree := by
  unfold inverseCleared
  apply natDegree_sum_le_of_forall_le
  intro k hk
  apply natDegree_sum_le_of_forall_le
  intro j _
  have yl : (cY : ContactPoly K).natDegree=0 := natDegree_C _
  have rl : (pullback a cR).natDegree≤1 := by
    rw [pb_r]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by simp [cR])
    · exact natDegree_mul_le.trans (by simp [cY])
  have pr : ((pullback a cR)^k).natDegree≤k :=
    natDegree_pow_le.trans (by simpa only [mul_one] using Nat.mul_le_mul_left k rl)
  have py : ((cY : ContactPoly K)^j).natDegree≤0 :=
    natDegree_pow_le.trans (by rw [yl,mul_zero])
  have p0 : (spatial ((G.coeff k).coeff j*a^(B-j-2*k))).natDegree=0 := natDegree_C _
  have mul := natDegree_mul_le (p:=spatial ((G.coeff k).coeff j*a^(B-j-2*k))) (q:=(cY : ContactPoly K)^j)
  apply natDegree_mul_le.trans
  have kk := le_natDegree_of_ne_zero (mem_support_iff.mp hk)
  omega

theorem inverse_contact (a : K[X]) (an : a≠0) (a2 : a.derivative.derivative=0) (D : ℕ) (G : ContactPoly K)
    (cap : ∀ k∈G.support,∀ j∈(G.coeff k).support,j+2*k≤2*D) (gd : contactDeriv G=0) :
    contactDeriv (inverseCleared a (2*D) G)=0 := by
  apply injective_pullback a an
  rw [←commutes_contact a a2,inverseCleared_right a (2*D) G cap,map_zero,contactDeriv_mul,gd,mul_zero,add_zero]
  have zero : (a^(2*D)).derivative=0 := by
    have c : ((2*D:ℕ):K)=0 := by
      push_cast
      simp [CharTwo.two_eq_zero]
    rw [derivative_pow,c,Polynomial.C_0,zero_mul,zero_mul]
  rw [spatial,contact_spatial,zero,map_zero,map_zero,zero_mul]

theorem cofactor_ordinate (a : K[X]) (an : a≠0) (F H G Fc : ContactPoly K) (B Bf J : ℕ)
    (hn : H≠0) (fd : ydeg Fc=4) (gd : ydeg G≤J)
    (cap : ∀ k∈H.support,∀ j∈(H.coeff k).support,j+2*k≤B)
    (factor : pullback a G=F*H)
    (clearF : pullback a Fc=spatial (a^Bf)*F) :
    ydeg (inverseCleared a B H)≤J-4 := by
  have Fcn : Fc≠0 := by
    intro z
    rw [z] at fd
    simp [ydeg] at fd
  have Hcn : inverseCleared a B H≠0 := by
    intro zero
    have e := inverseCleared_right a B H cap
    rw [zero,map_zero] at e
    exact (mul_ne_zero (C_ne_zero.mpr (C_ne_zero.mpr (pow_ne_zero _ an))) hn) e.symm
  have product : Fc*inverseCleared a B H=spatial (a^(Bf+B))*G := by
    apply injective_pullback a an
    rw [map_mul,map_mul,clearF,inverseCleared_right a B H cap,factor]
    rw [show pullback a (spatial (a^(Bf+B)))=spatial (a^(Bf+B)) from pb_spatial _ _]
    simp only [spatial,pow_add,map_mul]
    ring
  have mn : spatial (a^(Bf+B))≠0 := C_ne_zero.mpr (C_ne_zero.mpr (pow_ne_zero _ an))
  have Gn : G≠0 := by intro z; exact (mul_ne_zero Fcn Hcn) (by rw [product,z,mul_zero])
  have wd : ydeg (spatial (a^(Bf+B)))=0 := by
    apply Nat.eq_zero_of_le_zero
    rw [ydeg_le_iff]
    intro k
    rcases k with _ | k
    · simp only [spatial,coeff_C_zero,natDegree_C,le_refl]
    · simp only [spatial,coeff_C_of_ne_zero (Nat.succ_ne_zero k),natDegree_zero,le_refl]
  have e := congrArg ydeg product
  rw [ydeg_mul _ _ Fcn Hcn, ydeg_mul _ _ mn Gn, wd,zero_add,fd] at e
  omega

end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

end Merged_ScaledShearCofactor6407

-- merged module ScaledShearFactor6407
section Merged_ScaledShearFactor6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
open Polynomial B6401ContactKerD B6401QuotInterp B6407RectangularOrdinate
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

private noncomputable def rescale (a : K[X]) (D : ℕ) (p : BiPoly K) : BiPoly K :=
  ∑ j∈p.support,monomial j (p.coeff j*a^(D-j))

private theorem rescale_coeff (a : K[X]) (D j : ℕ) (p : BiPoly K) :
    (rescale a D p).coeff j=p.coeff j*a^(D-j) := by
  classical
  unfold rescale
  rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single j]
  · simp
  · intro i _ ne
    simp [coeff_monomial,Finsupp.single_apply,ne]
  · intro no
    rw [notMem_support_iff.mp no,zero_mul,coeff_monomial,Finsupp.single_apply]
    simp

private theorem rescale_degree (a : K[X]) (D : ℕ) (p : BiPoly K) :
    (rescale a D p).natDegree≤p.natDegree := by
  unfold rescale
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (le_natDegree_of_ne_zero (mem_support_iff.mp hj))

private theorem rescale_comp (a : K[X]) (D : ℕ) (p : BiPoly K) (pd : p.natDegree≤D) :
    (rescale a D p).comp (C a*X)=C (a^D)*p := by
  unfold rescale
  change (compRingHom (C a*X)) (∑ j∈p.support,monomial j (p.coeff j*a^(D-j)))=_
  rw [map_sum]
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have jD := (le_natDegree_of_ne_zero (mem_support_iff.mp hj)).trans pd
  simp only [coe_compRingHom_apply,monomial_comp,map_mul,mul_pow,←map_pow]
  rw [show a^D=a^(D-j)*a^j by rw [←pow_add,Nat.sub_add_cancel jD],map_mul]
  ring

private theorem linear_shape (F : ContactPoly K) (lin : F.natDegree≤1) :
    F=C (F.coeff 0)+C (F.coeff 1)*X := by
  nth_rw 1 [F.as_sum_range' 2 (lin.trans_lt (by decide))]
  simp [Finset.sum_range_succ,←C_mul_X_pow_eq_monomial]

/-- A cleared inverse of the original factor, with its fifth ordinate
coefficient cancelled by the logarithmic derivative identity. -/
theorem cleared_factor (a : K[X]) (an : a≠0) (F : ContactPoly K) (lin : F.natDegree≤1)
    (fdeg : (F.coeff 0).natDegree≤5) (hdeg : (F.coeff 1).natDegree=4)
    (log : a*(F.coeff 0).coeff 5=a.derivative*(F.coeff 1).coeff 4) :
    ∃ Fc : ContactPoly K,pullback a Fc=spatial (a^6)*F ∧ ydeg Fc=4 ∧ Fc.natDegree=1 := by
  let f := F.coeff 0
  let h := F.coeff 1
  let g0 := rescale a 6 f + (C a.derivative*rescale a 4 h)*X
  let g1 := rescale a 5 h
  let Fc : ContactPoly K := C g0+C g1*X
  have g0b : g0.natDegree≤5 := by
    apply (natDegree_add_le _ _).trans
    apply max_le ((rescale_degree _ _ _).trans fdeg)
    apply natDegree_mul_le.trans
    have z := (natDegree_C_mul_le a.derivative (rescale a 4 h)).trans ((rescale_degree _ _ _).trans hdeg.le)
    have x : (X : BiPoly K).natDegree≤1 := natDegree_X_le
    omega
  have g05 : g0.coeff 5=0 := by
    dsimp only [g0]
    rw [coeff_add,rescale_coeff,show (5:ℕ)=4+1 by decide,coeff_mul_X,coeff_C_mul,rescale_coeff]
    norm_num
    change f.coeff 5*a+a.derivative*h.coeff 4=0
    rw [mul_comm (f.coeff 5),show a*f.coeff 5=a.derivative*h.coeff 4 from log]
    exact CharTwo.add_self_eq_zero _
  have g0deg : g0.natDegree≤4 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rcases eq_or_ne j 5 with rfl|ne
    · exact g05
    · exact coeff_eq_zero_of_natDegree_lt (g0b.trans_lt (by omega))
  have g1deg : g1.natDegree=4 := by
    apply Nat.le_antisymm ((rescale_degree _ _ _).trans hdeg.le)
    apply le_natDegree_of_ne_zero
    rw [rescale_coeff,show (5:ℕ)-4=1 by decide,pow_one,←hdeg,coeff_natDegree]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr (by intro z; simp [z,h] at hdeg)) an
  have fc_degree : ydeg Fc=4 := by
    have c0 : Fc.coeff 0=g0 := by simp [Fc,coeff_mul_X]
    have c1 : Fc.coeff 1=g1 := by simp [Fc,coeff_mul_X]
    have ch : Fc.natDegree≤1 := (natDegree_add_le _ _).trans (max_le (by simp)
      (natDegree_mul_le.trans (by simp)))
    apply Nat.le_antisymm
    · apply (ydeg_le_iff _ _).mpr
      intro j
      rcases j with _|(_|j)
      · rw [c0]; exact g0deg
      · rw [c1,g1deg]
      · rw [coeff_eq_zero_of_natDegree_lt (ch.trans_lt (by omega)),natDegree_zero]; decide
    · have c := (ydeg_le_iff Fc _).mp le_rfl 1
      rwa [c1,g1deg] at c
  have sl : Fc.natDegree=1 := by
    apply Nat.le_antisymm ((natDegree_add_le _ _).trans (max_le (by simp)
      (natDegree_mul_le.trans (by simp))))
    apply le_natDegree_of_ne_zero
    have c1 : Fc.coeff 1=g1 := by simp [Fc,coeff_mul_X]
    rw [c1]
    intro z
    rw [z,natDegree_zero] at g1deg
    contradiction
  refine ⟨Fc,?_,fc_degree,sl⟩
  have pb (g : BiPoly K) : pullback a (C g)=C (g.comp (C a*X)) := by simp [pullback]
  have comp0 : g0.comp (C a*X)=C (a^6)*f+C (a^5*a.derivative)*h*X := by
    dsimp only [g0]
    rw [add_comp,mul_comp,mul_comp,C_comp,X_comp,rescale_comp _ _ _ (fdeg.trans (by decide)),
      rescale_comp _ _ _ hdeg.le]
    have hh : a^4*a=a^5 := by ring
    calc
      _ = C (a^6)*f+C a.derivative*C (a^4)*C a*h*X := by ring
      _ = _ := by rw [←C_mul,←C_mul,show a.derivative*a^4*a=a^5*a.derivative by ring]
  have comp1 : g1.comp (C a*X)=C (a^5)*h := rescale_comp _ _ _ (hdeg.le.trans (by decide))
  simp only [Fc,map_add,map_mul,pb,comp0,comp1]
  rw [show pullback a (X : ContactPoly K)=C (C a)*X+C (C a.derivative*X) by
    simpa only [cY,cR,map_mul] using pb_r a]
  rw [linear_shape F lin]
  simp only [spatial,map_mul,map_add,map_pow]
  have two : (2 : ContactPoly K)=0 := CharP.cast_eq_zero _ 2
  linear_combination two*(C (C a))^5*C (C a.derivative)*C h*C (X : BiPoly K)

theorem pullback_slope (a : K[X]) (G : ContactPoly K) :
    (pullback a G).natDegree≤G.natDegree := by
  let r : ContactPoly K := C (C a)*X+C (C a.derivative*X)
  have h : r.natDegree≤1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by simp)
    · exact (natDegree_C (C a.derivative*X : BiPoly K)).le.trans (by decide : (0:ℕ)≤1)
  change ((G.map _).comp r).natDegree≤G.natDegree
  rw [natDegree_comp]
  exact Nat.mul_le_mul natDegree_map_le h |>.trans_eq (mul_one _)

/-- Every nonzero cofactor of an integral pulled-back source injects, after
clearing, into a contact invariant polynomial with the full required caps. -/
theorem bounded_cleared_cofactor (w W s J D : ℕ) (hw : 1<w)
    (a : K[X]) (an : a≠0) (a2 : a.derivative.derivative=0)
    (F G H : ContactPoly K) (hn : H≠0) (lin : F.natDegree=1)
    (fdeg : (F.coeff 0).natDegree≤5) (hdeg : (F.coeff 1).natDegree=4)
    (log : a*(F.coeff 0).coeff 5=a.derivative*(F.coeff 1).coeff 4)
    (fd : contactDeriv F=0) (gd : contactDeriv G=0)
    (gw : wdeg (w+a.natDegree) G≤W) (gs : G.natDegree≤s) (gy : ydeg G≤J)
    (capD : (W-wdeg w F)/(w-1)≤D)
    (factor : pullback a G=F*H) :
    contactDeriv (inverseCleared a (2*D) H)=0 ∧
      (inverseCleared a (2*D) H).natDegree≤s-1 ∧
      wdeg (w+a.natDegree) (inverseCleared a (2*D) H)≤W-wdeg w F+2*D*a.natDegree ∧
      ydeg (inverseCleared a (2*D) H)≤J-4 := by
  have fn : F≠0 := by intro z; simp [z] at lin
  have ws := (weight_pullback w hw.le a G).trans gw
  rw [factor,wdeg_mul w fn hn] at ws
  have hwH : wdeg w H≤W-wdeg w F := by omega
  have ss := (pullback_slope a G).trans gs
  rw [factor,natDegree_mul fn hn,lin] at ss
  have ns : H.natDegree≤s-1 := by omega
  have hh : contactDeriv H=0 := by
    have c := commutes_contact a a2 G
    rw [factor,gd,map_zero,contactDeriv_mul,fd,zero_mul,zero_add] at c
    exact (mul_eq_zero.mp c).resolve_left fn
  have clear := support_clear_bound w (W-wdeg w F) D hw capD H hwH
  obtain ⟨Fc,e,yd,_⟩ := cleared_factor a an F lin.le fdeg hdeg log
  exact ⟨inverse_contact a an a2 D H clear hh,(inverse_slope a _ H).trans ns,
    (inverse_weight w hw.le a _ H clear).trans (Nat.add_le_add_right hwH _),
    cofactor_ordinate a an F H G Fc _ _ _ hn yd gy clear factor e⟩

end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

end Merged_ScaledShearFactor6407

-- merged module ScaledShearResultant6407
section Merged_ScaledShearResultant6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6407RectangularOrdinate
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

private theorem resultant_scale {R : Type*} [CommRing R] [CharP R 2]
    (f g : R[X]) (a : R) (s : ℕ) :
    resultant (f.comp (C a*X)) (g.comp (C a*X)) 1 s=a^s*resultant f g 1 s := by
  simp only [resultant_deg1_char2,Finset.mul_sum,comp_C_mul_X_coeff,pow_zero,mul_one,pow_one]
  apply Finset.sum_congr rfl
  intro j hj
  have n : j+(s-j)=s := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [mul_pow]
  -- Combine only the two powers of a; keep s-j unchanged in the other factors.
  have e : a^j*a^(s-j)=a^s := by rw [←pow_add,n]
  linear_combination e * g.coeff j * (f.coeff 0)^j * (f.coeff 1)^(s-j)

private theorem comp_affine (F : ContactPoly K) (a b : BiPoly K) :
    F.comp (C a*X+C b)=(taylor b F).comp (C a*X) := by
  simp [taylor_apply,comp_assoc,add_comp]

theorem resultant_pullback (a : K[X]) (an : a≠0) (F G : ContactPoly K) (s : ℕ)
    (f : F.natDegree=1) (g : G.natDegree≤s) :
    resultant (pullback a F) (pullback a G) 1 s =
      C (a^s)*(resultant F G 1 s).comp (C a*X) := by
  let M : BiPoly K→+*BiPoly K := compRingHom (C a*X)
  let Fa := F.map M
  let Ga := G.map M
  let b := (C a.derivative*X : BiPoly K)
  have inj : Function.Injective M :=
    (injective_iff_map_eq_zero M).mpr fun p hp =>
      (comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero an)).mp hp
  have fa : Fa.natDegree=1 := (natDegree_map_eq_of_injective inj _).trans f
  have ga : Ga.natDegree≤s := natDegree_map_le.trans g
  have eF : pullback a F=(taylor b Fa).comp (C (C a)*X) := comp_affine Fa (C a) b
  have eG : pullback a G=(taylor b Ga).comp (C (C a)*X) := comp_affine Ga (C a) b
  rw [eF,eG,resultant_scale,
    B6407ShearOrdinate.slope_resultant_translation Fa Ga b 1 s fa ga]
  change (C a)^s*resultant (F.map M) (G.map M) 1 s=_
  rw [resultant_map_map,←map_pow]
  rfl

theorem resultant_degree_of_clear (a : K[X]) (an : a≠0) (F Fc G : ContactPoly K)
    (s J B : ℕ) (sF : Fc.natDegree=1) (sG : G.natDegree≤s)
    (yF : ydeg Fc≤4) (yG : ydeg G≤J)
    (clear : pullback a Fc=spatial (a^B)*F) :
    (resultant F (pullback a G) 1 s).natDegree≤J+4*s := by
  have cap : (resultant Fc G 1 s).natDegree≤J+4*s := by
    rw [resultant_deg1_char2]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have h0 := (ydeg_le_iff Fc 4).mp yF 0
    have h1 := (ydeg_le_iff Fc 4).mp yF 1
    have g := (ydeg_le_iff G J).mp yG j
    have x := natDegree_pow_le_of_le j h0
    have y := natDegree_pow_le_of_le (s-j) h1
    have gx := natDegree_mul_le (p:=G.coeff j) (q:=Fc.coeff 0^j)
    have small : j≤s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact natDegree_mul_le.trans (by omega)
  let R := resultant F (pullback a G) 1 s
  by_cases z : R=0
  · change R.natDegree≤_
    rw [z,natDegree_zero]
    exact Nat.zero_le _
  have e := resultant_pullback a an Fc G s sF sG
  rw [clear,spatial,resultant_C_mul_left] at e
  have left : ((C (a^B) : BiPoly K)^s).natDegree=0 := by rw [←map_pow,natDegree_C]
  have lc : ((C (a^B) : BiPoly K)^s)≠0 := pow_ne_zero _ (C_ne_zero.mpr (pow_ne_zero _ an))
  change ((C (a^B) : BiPoly K)^s)*R=_ at e
  have q : (C (a^s)*(resultant Fc G 1 s).comp (C a*X)).natDegree≤J+4*s := by
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_comp]
    exact (Nat.mul_le_mul cap (natDegree_mul_le.trans (by simp))).trans_eq (mul_one _)
  rw [←e,natDegree_mul lc z,left,zero_add] at q
  exact q

end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

end Merged_ScaledShearResultant6407

-- merged module ScaledShearCoordinates6407
section Merged_ScaledShearCoordinates6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6402MixedDegree B6407RectangularOrdinate
open B6401FactorBound (cLiftZ cLiftZ_natDegree evalZContact_cLiftZ)
open B6402SeedCoordinates B6402QuotientSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field

private theorem mixed_zero_iff (G : ContactPoly (Polynomial K)) :
    mixed 0 G=wYZ 0 G := by
  have h : tilt 0 G=G := by simp [tilt,slopeScale]
  rw [mixed,h]

theorem lift_weight (w : ℕ) (F : ContactPoly K) :
    wdeg w (cLiftZ F)=wdeg w F := by
  have c (k j i : ℕ) : (((cLiftZ F).coeff k).coeff j).coeff i=C (((F.coeff k).coeff j).coeff i) := by
    simp only [cLiftZ,coeff_map,Polynomial.coe_mapRingHom]
  apply Nat.le_antisymm
  · apply (wdeg_le_iff _ _ _).mpr
    intro k j i ne
    rw [c] at ne
    exact (wdeg_le_iff _ _ _).mp le_rfl _ _ _ (C_ne_zero.mp ne)
  · apply (wdeg_le_iff _ _ _).mpr
    intro k j i ne
    apply (wdeg_le_iff _ _ _).mp le_rfl k j i
    rw [c]
    exact C_ne_zero.mpr ne

theorem lift_ordinate (F : ContactPoly K) : ydeg (cLiftZ F)=ydeg F := by
  have h (j : ℕ) : ((cLiftZ F).coeff j).natDegree=(F.coeff j).natDegree := by
    rw [cLiftZ,coeff_map]
    exact natDegree_map_eq_of_injective (Polynomial.map_injective _ C_injective) _
  apply Nat.le_antisymm
  · apply (ydeg_le_iff _ _).mpr
    intro j
    rw [h]
    exact (ydeg_le_iff _ _).mp le_rfl j
  · apply (ydeg_le_iff _ _).mpr
    intro j
    rw [←h]
    exact (ydeg_le_iff _ _).mp le_rfl j

theorem seedfree_lift (G : ContactPoly (Polynomial K)) (h : mixed 0 G≤0) :
    cLiftZ (evalZContact G 0)=G := by
  rw [mixed_zero_iff] at h
  exact B6402ScalarLift.seed_constant G h

theorem lift_contact_zero (F : ContactPoly K) (h : contactDeriv F=0) :
    contactDeriv (cLiftZ F)=0 := by
  have hZ : wYZ 0 (cLiftZ F)≤0 := (B6402ScalarLift.constant_height F).le
  have dZ : wYZ 0 (contactDeriv (cLiftZ F))≤0 := by
    rw [wYZ_le_iff]
    intro k j i _
    simpa only [zero_mul,add_zero] using
      B6401Main.degZ_contactDeriv_le (natDegree_Z_le_of_wYZ hZ) k j i
  have e := B6402ScalarLift.seed_constant (contactDeriv (cLiftZ F)) dZ
  change cLiftZ (evalZContact (contactDeriv (cLiftZ F)) 0)=_ at e
  rw [B6401Main.evalZContact_contactDeriv,evalZContact_cLiftZ,h] at e
  simpa [cLiftZ] using e.symm

noncomputable def scalarSource {w W s J : ℕ} (u : CappedSlots w W s 0 0 J→K) : ContactPoly K :=
  evalZContact (source 0 0 (extend w W s 0 0 J u)) 0

theorem scalarSource_bounds {w W s J : ℕ} (hw : 0<w) (u : CappedSlots w W s 0 0 J→K) :
    contactDeriv (scalarSource u)=0 ∧ (scalarSource u).natDegree≤s ∧
      wdeg w (scalarSource u)≤W ∧ ydeg (scalarSource u)≤J := by
  let G := source 0 0 (extend w W s 0 0 J u)
  obtain ⟨inv,sd,wt,sz⟩ := source_bounds hw (extend w W s 0 0 J u)
  have e : cLiftZ (scalarSource u)=G := seedfree_lift G sz
  have h1 : contactDeriv (scalarSource u)=0 := by
    unfold scalarSource
    rw [←B6401Main.evalZContact_contactDeriv,inv]
    simp [evalZContact]
  have h2 : (scalarSource u).natDegree=G.natDegree := (cLiftZ_natDegree _).symm.trans (congrArg natDegree e)
  have h3 : wdeg w (scalarSource u)=wdeg w G := (lift_weight w _).symm.trans (congrArg (wdeg w) e)
  have h4 : ydeg (scalarSource u)=ydeg G := (lift_ordinate _).symm.trans (congrArg ydeg e)
  exact ⟨h1,h2.le.trans sd,h3.le.trans wt,h4.le.trans (capped_source hw u)⟩

theorem scalarSource_spans {w W s J : ℕ} (hw : 0<w) (G : ContactPoly K)
    (inv : contactDeriv G=0) (sl : G.natDegree≤s) (wt : wdeg w G≤W)
    (yd : ydeg G≤J) : ∃ v : CappedSlots w W s 0 0 J→K,scalarSource v=G := by
  have z : mixed 0 (cLiftZ G)≤0 := by
    rw [mixed_zero_iff]
    exact (B6402ScalarLift.constant_height G).le
  obtain ⟨v,h⟩ := span_capped hw (cLiftZ G) (lift_contact_zero G inv)
    ((cLiftZ_natDegree G).le.trans sl) ((lift_weight w G).le.trans wt) z ((lift_ordinate G).le.trans yd)
  exact ⟨v,by rw [scalarSource,h,evalZContact_cLiftZ]⟩

end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

end Merged_ScaledShearCoordinates6407

-- merged module ScaledShearMaps6407
section Merged_ScaledShearMaps6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6402MixedDegree B6407RectangularOrdinate
open B6401FactorBound (cLiftZ)
open B6402SeedCoordinates B6402QuotientSpace
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field

noncomputable def scalarSourceLM (w W s J : ℕ) :
    (CappedSlots w W s 0 0 J→K)→ₗ[K]ContactPoly K where
  toFun := scalarSource
  map_add' u v := by simp [scalarSource,map_add,source_add,evalZContact,Polynomial.map_add]
  map_smul' c u := by
    unfold scalarSource
    rw [map_smul,source_smul]
    simp [cC,evalZContact,Polynomial.map_mul,
      Polynomial.map_C,eval_C,Algebra.smul_def]

noncomputable def pullbackLM (a : K[X]) : ContactPoly K→ₗ[K]ContactPoly K where
  toFun := pullback a
  map_add' := map_add _
  map_smul' r p := by
    rw [Algebra.smul_def,Algebra.smul_def,map_mul]
    congr 1
    exact pb_spatial _ _

noncomputable def liftLM : ContactPoly K→ₗ[K]ContactPoly (Polynomial K) where
  toFun := cLiftZ
  map_add' _ _ := by simp [cLiftZ,Polynomial.map_add]
  map_smul' r p := by simp [cLiftZ,Polynomial.coeff_smul,Algebra.smul_def,Polynomial.map_mul]

noncomputable def readLM (w W s : ℕ) :
    ContactPoly (Polynomial K)→ₗ[K](Slots w W s 0 0 → K) where
  toFun := B6402QuotientSpace.read w W s 0 0
  map_add' _ _ := by funext i; simp [B6402QuotientSpace.read,coord]
  map_smul' _ _ := by funext i; simp [B6402QuotientSpace.read,coord,Polynomial.coeff_smul]

noncomputable def scalarReadLM (w W s J : ℕ) :
    ContactPoly K→ₗ[K](CappedSlots w W s 0 0 J→K) :=
  (restrict w W s 0 0 J).comp ((readLM w W s).comp liftLM)

theorem scalar_left_inverse {w W s J : ℕ} (hw : 0<w) (u : CappedSlots w W s 0 0 J→K) :
    scalarReadLM w W s J (scalarSource u)=u := by
  let G := source 0 0 (extend w W s 0 0 J u)
  have sz : mixed 0 G≤0 := (source_bounds hw (extend w W s 0 0 J u)).2.2.2
  have e : cLiftZ (scalarSource u)=G := seedfree_lift G sz
  change restrict w W s 0 0 J (B6402QuotientSpace.read w W s 0 0 (cLiftZ (scalarSource u)))=u
  rw [e]
  have rd : B6402QuotientSpace.read w W s 0 0 G=extend w W s 0 0 J u := read_source hw _
  rw [rd,restrict_extend]

theorem scalar_right_inverse {w W s J : ℕ} (hw : 0<w) (p : ContactPoly K)
    (inv : contactDeriv p=0) (sl : p.natDegree≤s) (wg : wdeg w p≤W) (yd : ydeg p≤J) :
    scalarSource (scalarReadLM w W s J p)=p := by
  obtain ⟨u,e⟩ := scalarSource_spans hw p inv sl wg yd
  rw [←e,scalar_left_inverse hw]

noncomputable def inverseRectLM (a : K[X]) (D : ℕ) : ContactPoly K→ₗ[K]ContactPoly K where
  toFun G := ∑ k∈Finset.range (D+1),∑ j∈Finset.range (2*D+1),
    spatial ((G.coeff k).coeff j*a^(2*D-j-2*k))*cY^j*(pullback a cR)^k
  map_add' x y := by
    simp only [coeff_add,spatial,add_mul,map_add,Finset.sum_add_distrib]
  map_smul' c G := by
    simp only [Polynomial.coeff_smul,RingHom.id_apply,Finset.smul_sum,spatial,
      Polynomial.smul_C,←smul_mul_assoc]

theorem inverseRect_eq (a : K[X]) (D : ℕ) (G : ContactPoly K)
    (cap : ∀ k∈G.support,∀ j∈(G.coeff k).support,j+2*k≤2*D) :
    inverseRectLM a D G=inverseCleared a (2*D) G := by
  classical
  change (∑ k∈Finset.range (D+1),∑ j∈Finset.range (2*D+1),
    spatial ((G.coeff k).coeff j*a^(2*D-j-2*k))*cY^j*(pullback a cR)^k)=_
  unfold inverseCleared
  symm
  have supp : G.support⊆Finset.range (D+1) := by
    intro k hk
    obtain ⟨j,hj⟩ := nonempty_support_iff.mpr (mem_support_iff.mp hk)
    have h := cap k hk j hj
    exact Finset.mem_range.mpr (by omega)
  calc
    _ = ∑ k∈G.support,∑ j∈Finset.range (2*D+1),
        spatial ((G.coeff k).coeff j*a^(2*D-j-2*k))*cY^j*(pullback a cR)^k := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_subset
      · intro j hj
        have h := cap k hk j hj
        exact Finset.mem_range.mpr (by omega)
      · intro j _ no
        simp [notMem_support_iff.mp no,spatial]
    _ = _ := by
      apply Finset.sum_subset supp
      intro k _ no
      simp [notMem_support_iff.mp no,spatial]

end ProximityPrize.SubmissionBinaryLower.B6407ScaledShearPullback

end Merged_ScaledShearMaps6407
