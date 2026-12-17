import ProximityPrize.SubmissionLower.Band78A1_ClassIntro
import ProximityPrize.SubmissionLower.Gather80
namespace Band78A1.Early80
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false


noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6978.Band78A1.Helper5
  (helperBank helperReserve helperCutoff helper_rect_nonzero helper_rect_not_two helper_cutoff_fit
   helper_rect_common_caps)
open Koala6978.Band78A1.WideData
  (count bank freeShape reserve copies helperIdx free_checked cutoff cutoff_fit copies_fit
   terminalShape reserve_small introIndices free_ode_guard free_seed_small reserve_pos contentLimit)
open Koala6978.Band78A1.Wide (TerminalPass SurfacePass terminal_failure)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6978.Band2429.ExactRank
open K1 (I K p)
open K1_14 (L Shape Jet Seeds FX jetAt seedHasse atX graphEval)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape MarkResidues nodeL poleProduct)
open K1_14_2 (Ambient toJet jetMarkHom OnJet ODE fixedAt)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn Fits mass mass_mono sectionDegree
  sum_union_le ordinateIncl ODECaps CutCover weight dot emptyCut joinCuts joinCuts_cost sum_dot)
open K1_14_2_2_2 (ordinaryBudget ordinate_eq length_le_mass)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon SeedCover joinCovers joinCovers_covers joinCovers_degree joinCovers_points
  Surface Parent)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open P0_10R_1 (seed_projection)
open HelperPrefix (timesShape)
open MainPrefixSource (hasse_at_mark)
open Far6969RescueGeometry (Model Family word OnMark OnSurface contact_at_mark zero_of_contact
  label_injective proper_cut)
open HighCore82258_3 (envelope_caps)
open DifferentialContact (Native)
open PrefixRows (Common Prepared)
open P1_7_4 (ODEGuard Mass massQ massQ_mono dotQ dotQ_mono_mass dotQ_mono_weight dotQ_scale_add
  pairedCap running weightedBill bill_bound bill_bound_with_final final_credit_nonneg
  degreeVector introJump introWeight)
open P1_7_4_1 (SectionGeometry IntroFactors factorDegree factorMass factorMass_mono factorTariff
  weightedDegree tariff_step ordinary_charge residual_tariff collect proper_cover own_J_le_B
  own_caps retained_mass Stripped initial_factors strip irreducible_cut terminal_piece)
open P1_7_4_3 (mix)
open Research6970.Height2313.Lower6960.Prefix6969Rates (curveMarks mem_curveMarks)
open scoped Classical BigOperators
open Koala6978.Band78A1.WideShrink


open Band78A1.C10
open K1_14_3_2 (ProperPair)
open K1_14_2_2_2 (residualBudget)
open P0_10R_1 (section_bound component_height)

open K1_14_2_1_1 (view view_seedHasse)
open P1_7_4_1 (ownShape factorDegree_prod factorDegree_pow factorDegree_add caps_iff hasse_power)
set_option maxSynthPendingDepth 10
open UniqueFactorizationMonoid
namespace Peel92

private theorem split92 (i : Fin 2) (a : ℕ) (D Q : Jet) :
    seedHasse i a (D * Q) =
       ∑ b ∈ range (a+1), seedHasse i b Q * seedHasse i (a-b) D := by
  apply (view i).injective
  rw [mul_comm D Q, view_seedHasse, map_mul, hasseDeriv_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [map_sum,map_mul,view_seedHasse]

theorem cut {i : Fin 2} {a : ℕ} {D Q f : Jet}
    (nd : ¬ f ∣ seedHasse i a (D * Q)) :
    ∃ b ≤ a, ¬ f ∣ seedHasse i b Q := by
  by_contra! h
  apply nd
  rw [split92]
  exact Finset.dvd_sum fun b hb => dvd_mul_of_dvd_left (h b (by simpa using hb)) _

def at92 (z:K) (R:K[X]) : Jet →+* FX :=
   eval₂RingHom (eval₂RingHom (graphEval z) (atX R)) (atX R.derivative)

private theorem zero92 (i : Fin 2) (D : Jet) : seedHasse i 0 D = D := by
  apply (view i).injective
  rw [view_seedHasse,hasseDeriv_zero']

theorem peel {i : Fin 2} {r : ℕ} {D Q : Jet} {z : K} {R : K[X]}
    (dn : jetAt D z R ≠ 0)
    (all : ∀ a ≤ r, jetAt (seedHasse i a (D * Q)) z R = 0)
    (a : ℕ) (h : a ≤ r) : jetAt (seedHasse i a Q) z R = 0 := by
  change at92 z R D ≠ 0 at dn
  change at92 z R (seedHasse i a Q) = 0
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    have ha := all a h
    change at92 z R (seedHasse i a (D * Q)) = 0 at ha
    rw [split92,Finset.sum_range_succ,map_add,map_mul,Nat.sub_self,zero92,map_sum] at ha
    have low : (∑ b ∈ range a, at92 z R (seedHasse i b Q * seedHasse i (a-b) D)) = 0 := by
      exact Finset.sum_eq_zero fun b hb => by
        rw [map_mul,ih b (mem_range.mp hb) (le_trans (mem_range.mp hb).le h),zero_mul]
    rw [low,zero_add] at ha
    exact (mul_eq_zero.mp ha).resolve_right dn

theorem avoids {T : Finset Jet} {r : ℕ} {z:K} {R:K[X]}
    (hne : ¬∃ f ∈ T, jetAt f z R = 0) :
    jetAt (∏ f ∈ T, f^(r+1)) z R ≠ 0 := by
  change at92 z R _ ≠ 0
  rw [map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun f hf => by
    rw [map_pow]
    exact pow_ne_zero _ (fun h => hne ⟨f,hf,h⟩)

theorem strip {P R : Jet} {s : Shape} {T:Finset Jet} (hT : IntroFactors P T)
    (rn:R≠0) (hc:RowCaps R s) (small:s.U<K1.p) (r:ℕ)
    (all:∀ f∈T,∀i a, a≤r → f ∣ seedHasse i a R) :
    ∃ Q : Jet, Q ≠ 0 ∧ R = (∏ f ∈ T, f^(r+1)) * Q ∧
       ∀ j, factorDegree Q j + (r+1)*factorMass T j ≤ degreeVector s j := by
  have hd : (∏ f ∈ T, f^(r+1)) ∣ R := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro f hf g hg hne
      exact (hT.pairwise hf hg hne).pow_left.pow_right
    · intro f hf
      exact hasse_power (hT.factors f hf).1 (hT.factors f hf).2.2.1 rn hc small (all f hf)
  obtain ⟨Q,hq⟩:=hd
  have mn : (∏ f ∈ T, f^(r+1)) * Q ≠ 0 := hq ▸ rn
  refine ⟨Q,right_ne_zero_of_mul mn,hq,?_⟩
  intro j
  have eq := (caps_iff _ _).mp hc j
  rw [hq,factorDegree_add (left_ne_zero_of_mul mn) (right_ne_zero_of_mul mn),
    factorDegree_prod (fun f hf=>pow_ne_zero _ (hT.factors f hf).1.ne_zero)] at eq
  rw [add_comm, factorMass, Finset.mul_sum]
  exact le_trans (le_of_eq (congrArg (· + factorDegree Q j) (Finset.sum_congr rfl fun f hf =>
    (factorDegree_pow (hT.factors f hf).1.ne_zero _ j).symm))) eq

abbrev Qty := Fin 3 → ℕ

def coupon (r:ℕ) (d t:Qty) : Fin 4 → ℕ :=
  ![r*(d 0*t 1),r*(d 1*t 2+d 2*t 1),r*(d 0*t 2+d 2*t 0),r*(d 2*t 2)]

theorem ordered {P : Jet} {D : Finset Jet} (hD:IntroFactors P D) :
    factorMass D 1 ≤ factorMass D 0 := by
  apply Finset.sum_le_sum
  intro f hf
  exact own_J_le_B (hD.factors f hf).1.ne_zero

private theorem join92 (d t r a b:ℕ) (le:a+r*t≤b) :
    a*d+r*(d*t)≤b*d := by
  simpa only [add_mul,mul_assoc,mul_comm t d] using Nat.mul_le_mul_right d le

private theorem delta92 (b j x y : ℕ) (l:j≤b) (p:y≤x) :
    j*x+(b-j)*y = j*(x-y)+b*y := by
  have h := Nat.mul_sub j x y
  have q := Nat.sub_mul b j y
  have i:=Nat.mul_le_mul_left j p
  have f:=Nat.mul_le_mul_right y l
  omega

theorem saved (b u : Shape) (d t:Qty) (r:ℕ)
    (bl:b.J≤b.B) (ul:u.J≤u.B) (dl:d 1≤d 0) (tl:t 1≤t 0)
    (bounded:∀ j, degreeVector u j+r*t j≤degreeVector b j) (k:Fin 4) :
    classMass u d k + coupon r d t k ≤ classMass b d k := by

  have bb : u.B+r*t 0≤b.B:=bounded 0
  have bj : u.J+r*t 1≤b.J:=bounded 1
  have bu : u.U+r*t 2≤b.U:=bounded 2
  fin_cases k <;> simp [classMass, coupon, introWeight, Fin.sum_univ_three]
  · have hb := join92 (d 1) (t 1) r u.B b.B
      ((Nat.add_le_add_left (Nat.mul_le_mul_left r tl) u.B).trans bb)
    have hj := join92 (d 0-d 1) (t 1) r u.J b.J bj
    rw [delta92 _ _ _ _ ul dl, delta92 _ _ _ _ bl dl]
    have eq : r*((d 0 - d 1)*t 1) + r*(d 1*t 1) = r*(d 0*t 1) := by
      rw [← mul_add,← add_mul,Nat.sub_add_cancel dl]
    omega
  · have j:=join92 (d 2) (t 1) r u.J b.J bj
    have l:=join92 (d 1) (t 2) r u.U b.U bu
    rw [mul_add r];omega
  · have j:=join92 (d 2) (t 0) r u.B b.B bb
    have l:=join92 (d 0) (t 2) r u.U b.U bu
    rw [mul_add r];omega
  · exact join92 (d 2) (t 2) r u.U b.U bu

end Peel92
end
end Band78A1.Early80

