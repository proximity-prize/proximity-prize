import ProximityPrize.SubmissionBinaryLower.NativePlaceFourth6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaSource6407
import ProximityPrize.SubmissionBinaryLower.FourthScalar47

-- Source unit FourthLoc47.lean
section UnitOfFourthLoc47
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


noncomputable def low (D : KerD45Data) : Finset I := Finset.univ.filter (fun i => D.k i < 2)
noncomputable def off (S : KerD45Syzygy D) : Finset I :=
  Finset.univ.filter (fun i => 2 ≤ D.k i ∧ i ∉ planeIndices S)
noncomputable def loc (A : Finset I) : K[X] := ∏ i ∈ A, (X-C (BinaryIRSProfile.domain i))

theorem loc_nonzero (A : Finset I) : loc A ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _

theorem loc_deg (A : Finset I) : (loc A).natDegree=A.card := by
  unfold loc
  rw [natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero (BinaryIRSProfile.domain i))]
  simp

private theorem pair_count {J : Type*} [Fintype J] [DecidableEq J] (k : J→ℕ) :
    (Finset.univ.filter fun i => k i < 2).card =
      (Finset.univ.filter fun i => k i = 0).card + (Finset.univ.filter fun i => k i = 1).card := by
  let s := Finset.univ.filter fun i => k i = 0
  let t := Finset.univ.filter fun i => k i = 1
  have he : (Finset.univ.filter fun i => k i < 2) = s ∪ t := by ext i; simp [s,t]; omega
  have hd : Disjoint s t := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    have := (Finset.mem_filter.mp hi).2
    have := (Finset.mem_filter.mp hj).2
    omega
  rw [he]; exact Finset.card_union_of_disjoint hd

theorem low_card (D : KerD45Data) : (low D).card=D.n0+D.n1 := by
  unfold low KerD45Data.n0 KerD45Data.n1
  exact pair_count D.k

theorem loc_split (S : KerD45Syzygy D) :
    Ndom = loc (low D)*loc (off S)*loc (highPlaneSites S) := by
  have hd : Disjoint (low D) (off S) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    exact not_lt.mpr (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hi).2
  have hf : Disjoint (low D ∪ off S) (highPlaneSites S) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨hm,hk⟩ := Finset.mem_filter.mp hj
    rcases Finset.mem_union.mp hi with a|a
    · exact not_lt.mpr hk (Finset.mem_filter.mp a).2
    · exact (Finset.mem_filter.mp a).2.2 hm
  have he : (Finset.univ : Finset I) = (low D ∪ off S) ∪ highPlaneSites S := by
    ext i
    by_cases h : i ∈ planeIndices S <;> by_cases q : 2 ≤ D.k i <;>
      simp [highPlaneSites,low,off,h,q] <;> omega
  unfold Ndom loc
  rw [he, Finset.prod_union hf, Finset.prod_union hd]

theorem loc_sum (S : KerD45Syzygy D) :
    (low D).card+(off S).card+(highPlaneSites S).card=2097152 := by
  have h := locator_degree
  rw [loc_split S,natDegree_mul (mul_ne_zero (loc_nonzero _) (loc_nonzero _)) (loc_nonzero _),
    natDegree_mul (loc_nonzero _) (loc_nonzero _),loc_deg,loc_deg,loc_deg] at h
  exact h

theorem loc_dvd_pow {P : K[X]} (A : Finset I) (k : ℕ)
    (div : ∀ i∈A, (X-C (BinaryIRSProfile.domain i))^k ∣ P) : (loc A)^k ∣ P := by
  unfold loc
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    apply IsCoprime.pow
    let x := BinaryIRSProfile.domain i
    let y := BinaryIRSProfile.domain j
    have hn : y-x≠0 := sub_ne_zero.mpr (fun h => hij (BinaryIRSProfile.domain.injective h.symm))
    refine ⟨C (y-x)⁻¹, -C (y-x)⁻¹, ?_⟩
    change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
    calc
      _ = C (y-x)⁻¹*C (y-x) := by rw [map_sub]; ring
      _ = 1 := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  · exact div

theorem loc_factor (i : I) (A : Finset I) (hi : i∈A) :
    X-C (BinaryIRSProfile.domain i) ∣ loc A :=
  Finset.dvd_prod_of_mem _ hi

theorem middle_m (D : KerD45Data) :
    ∃ m : K[X], D.gj 1*(loc (low D))^2 = Ndom*m := by
  have eq : Ndom = loc Finset.univ := rfl
  rw [eq]
  change loc Finset.univ ∣ D.gj 1*(loc (low D))^2
  rw [← pow_one (loc Finset.univ)]
  apply loc_dvd_pow
  intro i _
  rw [pow_one]
  by_cases hi : D.k i < 2
  · exact dvd_mul_of_dvd_right (dvd_pow (loc_factor i _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)) (by decide)) _
  · apply dvd_mul_of_dvd_left
    simpa only [pow_one] using (pow_dvd_pow (X-C (BinaryIRSProfile.domain i)) (by omega : 1≤2*D.k i-3)).trans
      (B6407HighThreeProfile.native_middle_contact (D:=D) i)

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthLoc47

-- Source unit FourthResidual47.lean
section UnitOfFourthResidual47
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


theorem recv47 (D : KerD45Data) (i : I) :
    (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣
      D.gj 2*(C (D.y i))^4+D.gj 1*(C (D.y i))^2+D.gj 0 := by
  set x := BinaryIRSProfile.domain i
  set y := D.y i
  have f1_at : D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0 := by
    rw [D.f1_eq_sum,Fin.sum_univ_three]
    simp [eval_add,eval_mul,eval_C,eval_pow,eval_X]
    ring
  have shift : (D.f1.eval (C y)).comp (C x+X)=(shiftBi x y D.f1).coeff 0 := by
    rw [coeff_zero_eq_eval_zero]
    unfold shiftBi
    rw [eval_comp,eval_add,eval_C,eval_X,add_zero]
    have e := (Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=D.f1) (C y)).symm
    simpa only [coe_compRingHom,C_comp] using e
  rw [←f1_at]
  apply pow_dvd_of_shift_coeff_zero _ x _
  intro j hj
  rw [shift]
  exact (D.local_biMult_f0_f1 i).2 j 0 (by omega)


/-- An order at least three supplies a common linear factor. The Hasse
operator gains three powers of it. Dividing first leaves the four powers
from an incident plane point available independently. -/
private theorem order46 (a b c δ R M κ : K[X]) (x y : K)
    (hκ : hasseDeriv 2 M = κ*M.derivative) (flat : δ.derivative=0)
    (dom : M.eval x=0) (lead : (X-C x)∣a) (mid : (X-C x)^2∣b)
    (root : (X-C x)^4 ∣ a*(C y)^4 + b*(C y)^2+c) :
    (X-C x)^3 ∣ op a κ (M*(b*R^2+c*δ^2)) ∧
    (R.eval x=δ.eval x*y → (X-C x)^7 ∣ op a κ (M*(b*R^2+c*δ^2))) := by
  let ℓ := X-C x
  have ln : ℓ ≠ 0 := X_sub_C_ne_zero _
  have mid1 : ℓ∣b := (dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans mid
  have low : ℓ∣c := by
    have d := dvd_sub ((dvd_pow_self ℓ (by decide : (4:ℕ)≠0)).trans root)
      (dvd_add (dvd_mul_of_dvd_left lead ((C y)^4)) (dvd_mul_of_dvd_left mid1 ((C y)^2)))
    rwa [add_sub_cancel_left] at d
  obtain ⟨A,ha⟩ : ∃ A, a=ℓ*A := lead
  obtain ⟨B,hb⟩ : ∃ B, b=ℓ*B := mid1
  obtain ⟨G,hc⟩ : ∃ G, c=ℓ*G := low
  have mb : ℓ∣B := by
    rw [hb,pow_two] at mid
    exact (mul_dvd_mul_iff_left ln).mp mid
  have rc : ℓ^3∣A*(C y)^4+B*(C y)^2+G := by
    apply (mul_dvd_mul_iff_left ln).mp
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc ℓ B,← ha,← hb,← hc,← pow_succ']
    exact root
  rw [ha,hb,hc,show M*(ℓ*B*R^2+ℓ*G*δ^2)=ℓ*(M*(B*R^2+G*δ^2)) by ring,
    B6407ZeroMiddle.op_common_factor]
  refine ⟨dvd_mul_right _ _,fun on => ?_⟩
  rw [show (7:ℕ)=3+4 by decide,pow_add]
  exact mul_dvd_mul dvd_rfl (op_local_dvd A B G δ R M κ hκ flat x y dom on
    (dvd_iff_isRoot.mp mb) rc)

private theorem weight_sum46 {J : Type*} [Fintype J] [DecidableEq J] (G : Finset J) (k : J→ℕ) :
    (∑ i, ((if i∈G then 4 else 0)+(if 3≤ k i then 3 else 0))) =
      4*G.card + 3*(Finset.univ.filter fun i => 3 ≤ k i).card := by
  have ge : Finset.univ.filter (fun i => i∈G) = G := by ext; simp
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,ge,
    Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul]
  ring


noncomputable def OpSite (S : KerD45Syzygy D) (κ : K[X]) : K[X] :=
  op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))

theorem get_residual (S : KerD45Syzygy D) (κ : K[X])
    (hκ : hasseDeriv 2 Ndom = κ*Ndom.derivative)
    (pn : OpSite S κ ≠ 0) : ∃ E : K[X], E ≠ 0 ∧
      OpSite S κ = loc (highPlaneSites S)^4*E ∧ 3*D.n3 ≤ E.natDegree := by
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let δ := S.p.comp (X^2)
  let G := highPlaneSites S
  let H := Ndom*(b*S.R^2+c*δ^2)
  let P := op a κ H
  let w (i : I) := (if i∈G then 4 else 0)+(if 3≤ D.k i then 3 else 0)
  have dv (i : I) (_ : i∈(Finset.univ : Finset I)) :
      (X-C (BinaryIRSProfile.domain i))^(w i) ∣ P := by
    have rb := recv47 D i
    have md := B6407HighThreeProfile.native_middle_contact (D:=D) i
    by_cases three : 3≤ D.k i
    · have ad : (X-C (BinaryIRSProfile.domain i)) ∣ a := by
        simpa only [pow_one] using (pow_dvd_pow _ (by omega : 1≤2*D.k i-5)).trans (D.pow_dvd_g2_of_k i)
      have dd := order46 a b c δ S.R Ndom κ (BinaryIRSProfile.domain i) (D.y i) hκ
        (derivative_comp_square _) (locator_root i) ad
        ((pow_dvd_pow _ (by omega : 2 ≤ 2*D.k i-3)).trans md)
        ((pow_dvd_pow _ (by omega : 4 ≤ 2*D.k i-1)).trans rb)
      by_cases good : i∈G
      · simp only [w,if_pos good,if_pos three]
        exact dd.2 (in_plane_value S (Finset.mem_filter.mp good).1)
      · simp only [w,if_neg good,if_pos three]
        exact dd.1
    by_cases good : i∈G
    · obtain ⟨on,high⟩ := Finset.mem_filter.mp good
      have bd : (X-C (BinaryIRSProfile.domain i)) ∣ b := by
        simpa only [pow_one] using (pow_dvd_pow _ (by omega : 1≤2*D.k i-3)).trans md
      simp only [w,if_pos good,if_neg three]
      exact op_local_dvd a b c δ S.R Ndom κ hκ (derivative_comp_square _)
        (BinaryIRSProfile.domain i) (D.y i) (locator_root i) (in_plane_value S on)
        (dvd_iff_isRoot.mp bd) ((pow_dvd_pow _ (by omega : 3 ≤ 2*D.k i-1)).trans rb)
    · simp [w,good,three]
  have low := sum_ord_le_natDegree_of_dvd Finset.univ BinaryIRSProfile.domain
    BinaryIRSProfile.domain.injective P pn w dv
  have eq : ∑ i, w i = 4*G.card + 3*D.n3 := by
    unfold KerD45Data.n3
    exact weight_sum46 G D.k
  rw [eq] at low
  have div4 : (loc G)^4 ∣ P := by
    apply loc_dvd_pow
    intro i hi
    have d := dv i (Finset.mem_univ _)
    have h : 4 ≤ w i := by simp [w,hi]
    exact (pow_dvd_pow _ h).trans d
  obtain ⟨E,he⟩ := div4
  have en : E ≠ 0 := by
    intro hh
    apply pn
    change P=0
    rw [he,hh,mul_zero]
  refine ⟨E,en,he,?_⟩
  rw [he,natDegree_mul (pow_ne_zero _ (loc_nonzero _)) en,natDegree_pow,loc_deg] at low
  exact Nat.le_of_add_le_add_left low

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthResidual47

-- Source unit FourthCaps47.lean
section UnitOfFourthCaps47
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

private theorem card_plane47 {D : KerD45Data} (S : KerD45Syzygy D) :
    (highPlaneSites S).card = S.n2U + S.n3U := by
  classical
  let s := (Finset.univ : Finset BinaryIRSProfile.Index).filter fun i => D.k i = 2 ∧ S.isU0 i
  let t := (Finset.univ : Finset BinaryIRSProfile.Index).filter fun i => 3 ≤ D.k i ∧ S.isU0 i
  have dis : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro i hs ht
    have a := ((Finset.mem_filter.mp hs).2).1
    have b := ((Finset.mem_filter.mp ht).2).1
    omega
  have e : highPlaneSites S = s ∪ t := by
    ext i
    simp only [highPlaneSites, planeIndices, Finset.mem_union, s, t, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hu, hi⟩
      by_cases h₂ : D.k i = 2
      · exact Or.inl ⟨h₂, hu⟩
      · exact Or.inr ⟨by omega, hu⟩
    · rintro (⟨hi, hu⟩ | ⟨hi, hu⟩) <;> exact ⟨hu, by omega⟩
  rw [e, Finset.card_union_of_disjoint dis]
  have s_card : s.card = S.n2U := by
    unfold n2U
    apply congrArg Finset.card
    ext i
    simp only [s, Finset.mem_filter]
  have t_card : t.card = S.n3U := by
    unfold n3U
    apply congrArg Finset.card
    ext i
    simp only [t, Finset.mem_filter]
  rw [s_card, t_card]

noncomputable def cost (D : KerD45Data) : ℕ := D.W_F + 1 - 5*wY
noncomputable def delta (S : KerD45Syzygy D) := S.p.comp (X^2)
noncomputable def over47 (S : KerD45Syzygy D) : ℕ :=
  S.R.natDegree - (delta S).natDegree - wY

theorem delta_nonzero (S : KerD45Syzygy D) : delta S ≠ 0 :=
  fun h => S.hp ((comp_X_sq_eq_zero_iff _).mp h)

theorem degABC (D : KerD45Data) :
    (D.gj 2).natDegree ≤ cost D ∧ (D.gj 1).natDegree ≤ cost D+2*wY ∧
    (D.gj 0).natDegree ≤ cost D+4*wY := by
  have a := D.natDegree_gj_le 2
  have b := D.natDegree_gj_le 1
  have c := D.natDegree_gj_le 0
  norm_num at a b c
  unfold cost
  omega

theorem syz_degree (S : KerD45Syzygy D) :
    (delta S).natDegree+over47 S+S.Q2.natDegree+1 ≤ 4*wY+2*cost D := by
  have lo := D.hWF_lo
  have pd := S.two_mul_natDegree_p_add_Q2_le
  have rd := R_degree_plus_Q2_native S
  unfold cost over47 delta
  rw [natDegree_comp_X_sq]
  omega

theorem Q2_lower47 (S : KerD45Syzygy D) :
    4*(D.n2+2*D.n3) ≤ S.Q2.natDegree+2*(highPlaneSites S).card := by
  rw [card_plane47]
  have eq := S.Q2_U_bound
  omega

theorem residual_caps (S : KerD45Syzygy D) (κ E : K[X]) (kd : κ.natDegree≤0)
    (en : E≠0) (he : OpSite S κ = loc (highPlaneSites S)^4*E) (eh : 3*D.n3 ≤ E.natDegree)
    (sh : 1000*cost D+1310*(D.n0+D.n1) ≤ 300469000+1195*D.n3) :
    Caps (cost D) (loc (low D)).natDegree D.n3 (delta S).natDegree
      (loc (off S)).natDegree (over47 S) E.natDegree ∧
    (E.natDegree:ℤ) ≤ 2*((D.gj 2).natDegree:ℤ)+cost D-2097156+
      2*((delta S).natDegree+2*(((loc (low D)).natDegree:ℤ)+(loc (off S)).natDegree)+over47 S) := by
  have ns := D.n_sum_eq_N
  have ls := loc_sum S
  rw [low_card] at ls
  have ql := Q2_lower47 S
  have sd := syz_degree S
  have af := degABC D
  let e := (delta S).natDegree + over47 S
  have dr : S.R.natDegree ≤ wY+e := by unfold e over47; omega
  have dd : (delta S).natDegree≤ e := Nat.le_add_right _ _
  have tp : (D.gj 1 * S.R^2).natDegree ≤ 4*wY+cost D+2*e := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow]; omega
  have tq : (D.gj 0 * (delta S)^2).natDegree ≤ 4*wY+cost D+2*e := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow]; omega
  let J := Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)
  have dj : J.natDegree ≤ 2097152+(4*wY+cost D+2*e) := by
    apply natDegree_mul_le.trans
    rw [locator_degree]
    exact Nat.add_le_add_left ((natDegree_add_le _ _).trans (max_le tp tq)) _
  have od := op_degree (D.gj 2) κ J (D.gj 2).natDegree J.natDegree le_rfl kd le_rfl
  change (OpSite S κ).natDegree ≤ _ at od
  rw [he,natDegree_mul (pow_ne_zero _ (loc_nonzero _)) en,natDegree_pow,loc_deg] at od
  rw [loc_deg,loc_deg,low_card]
  norm_num [B6401Params.N] at ns
  norm_num [wY] at sd dj
  unfold e at dj
  exact ⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩,by omega⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthCaps47

-- Source unit FourthNorm47.lean
section UnitOfFourthNorm47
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


theorem syz_num (S : KerD45Syzygy D) (p q r : K[X])
    (pn : S.P0=0) (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    ∃ P : K[X], P≠0 ∧ P^2=p^2+q*r ∧ P^4=(delta S)^2*(S.Q2.comp (X^2)) ∧
      r*(delta S)^2=q*S.R^2 ∧ q*S.R=delta S*(P+p) := by
  obtain ⟨ab,ac,bc⟩ := native_Wronskians S
  have pq := p2.trans ac
  have qq := q2.trans ab
  have rq := r2.trans bc
  have z : r*(delta S)^2=q*S.R^2 := by
    have eq := native_P0_comp S
    rw [pn,zero_comp] at eq
    have v := congrArg (fun x => delta S*x) eq
    change delta S*0 = delta S*((delta S)^4*S.M10.comp (X^2)+S.R^4*S.M21.comp (X^2)) at v
    have vv : (r*(delta S)^2+q*S.R^2)^2=0 := by
      rw [add_pow_char _ _ 2,mul_pow,mul_pow,rq,qq]
      unfold delta at *
      linear_combination -v
    exact (eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp vv)).trans (CharTwo.neg_eq _)
  have dn := delta_nonzero S
  have div : delta S ∣ q*S.R := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
    use q*r
    calc
      _ = q*(q*S.R^2) := by ring
      _ = _ := by rw [← z]; ring
  obtain ⟨U,hu⟩ := div
  have uu : U^2=q*r := by
    apply mul_left_cancel₀ (pow_ne_zero 2 dn)
    rw [← mul_pow,← hu]
    calc
      _ = q*(q*S.R^2) := by ring
      _ = _ := by rw [← z]; ring
  let P := U+p
  have dp : P^2=p^2+q*r := by rw [show P=U+p from rfl,add_pow_char _ _ 2,uu,add_comm]
  have dp4 : P^4=(delta S)^2*S.Q2.comp (X^2) := by
    rw [show (4:ℕ)=2*2 from rfl,pow_mul,dp,add_pow_char _ _ 2,mul_pow,pq,qq,rq,native_Q2_comp]
    unfold delta;ring
  have v0 : P ≠ 0 := by
    intro hp
    have v : (delta S)^2*S.Q2.comp (X^2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 dn) (fun h => S.Q2_ne_zero ((comp_X_sq_eq_zero_iff _).mp h))
    exact v (by rw [← dp4,hp,zero_pow (by decide)])
  refine ⟨P,v0,dp,dp4,z,?_⟩
  rw [hu,show P+p=U from by unfold P;rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]]

noncomputable def polyF (a b c δ R : K[X]) : K[X] := a*R^4+b*δ^2*R^2+c*δ^4

theorem polyF_id (a b c δ R p q r P : K[X]) (p2 : p^2=(a*c).derivative)
    (q2 : q^2=(a*b).derivative) (r2 : r^2=(b*c).derivative)
    (z : r*δ^2=q*R^2) (dp : P^2=p^2+q*r) :
    q^2*polyF a b c δ R=b*δ^4*P^2 := by
  have syz : a*r^2+c*q^2=b*p^2 := by
    rw [p2,q2,r2,derivative_mul,derivative_mul,derivative_mul]
    linear_combination (b.derivative*a*c)*CharTwo.two_eq_zero (R:=K[X])
  unfold polyF
  rw [dp]
  calc
    _ = a*(q*R^2)^2+b*δ^2*q*(q*R^2)+c*q^2*δ^4 := by ring
    _ = (a*r^2+c*q^2)*δ^4+b*δ^4*q*r := by rw [←z];ring
    _ = _ := by rw [syz]; ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthNorm47

-- Source unit FourthNum47.lean
section UnitOfFourthNum47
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


theorem loc_nonlow (S : KerD45Syzygy D) :
    (loc (off S) * loc (highPlaneSites S))^4 * (loc (off S))^4 ∣ S.Q2.comp (X^2) := by
  let G := highPlaneSites S
  let O := off S
  let w (i : I) := (if i∈O then 8 else 0)+(if i∈G then 4 else 0)
  have he : (∏ i : I, (X-C (BinaryIRSProfile.domain i))^w i) =
      (loc O*loc G)^4*(loc O)^4 := by
    have ofil : Finset.univ.filter (fun i => i∈O) = O := by ext; simp
    have gfil : Finset.univ.filter (fun i => i∈G) = G := by ext; simp
    simp only [w,pow_add,Finset.prod_mul_distrib]
    have pi (x : K[X]) (h : Prop) [Decidable h] (k : ℕ) :
        x ^ (if h then k else 0) = (if h then x^k else 1) := by split <;> simp
    simp only [pi]
    rw [← Finset.prod_filter, ← Finset.prod_filter, ofil, gfil, Finset.prod_pow, Finset.prod_pow]
    unfold loc;ring
  rw [←he]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    apply IsCoprime.pow
    let x := BinaryIRSProfile.domain i
    let y := BinaryIRSProfile.domain j
    have hn : y-x≠0 := sub_ne_zero.mpr (fun h => hij (BinaryIRSProfile.domain.injective h.symm))
    refine ⟨C (y-x)⁻¹, -C (y-x)⁻¹, ?_⟩
    change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
    calc
      _ = C (y-x)⁻¹*C (y-x) := by rw [map_sub]; ring
      _ = 1 := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  intro i _
  by_cases out : i∈O
  · obtain ⟨hi,hn⟩ := (Finset.mem_filter.mp out).2
    have ng : i∉G := fun h => hn (Finset.mem_filter.mp h).1
    have no : ¬S.isU0 i := fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have d := (pow_dvd_comp_X_sq_iff _ _ _).mpr (S.pow_dvd_Q2_U1 i no)
    apply (pow_dvd_pow _ _).trans d
    simp [w,out,ng]
    split_ifs <;> omega
  by_cases inn : i∈G
  · have hi := (Finset.mem_filter.mp inn).2
    have d := (pow_dvd_comp_X_sq_iff _ _ _).mpr (S.pow_dvd_Q2_U0 i)
    apply (pow_dvd_pow _ _).trans d
    simp [w,out,inn]
    split_ifs <;> omega
  simp [w,out,inn]

theorem split_num (S : KerD45Syzygy D) (P : K[X]) (np : P≠0)
    (dp : P^4=(delta S)^2*(S.Q2.comp (X^2))) :
    ∃ B : K[X], B≠0 ∧ P=loc (off S)*loc (highPlaneSites S)*B ∧
      delta S * (loc (off S))^2 ∣ B^2 ∧
      2*B.natDegree+5+over47 S≤2*cost D+2*(loc (low D)).natDegree := by
  let G := loc (highPlaneSites S)
  let O := loc (off S)
  have gon : O * G ≠ 0 := mul_ne_zero (loc_nonzero _) (loc_nonzero _)
  obtain ⟨Zq,hz⟩ := loc_nonlow S
  rw [hz] at dp
  have div : O * G ∣ P := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 4≠0)).mp
    rw [dp];exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  obtain ⟨B,hb⟩ := div
  have bn : B≠0 := right_ne_zero_of_mul (hb ▸ np : O * G * B≠0)
  refine ⟨B,bn,hb,?_,?_⟩
  · apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
    use Zq
    apply mul_left_cancel₀ (pow_ne_zero 4 gon)
    change (O*G)^4 * (B^2)^2 = (O*G)^4 * ((delta S * O^2)^2 * Zq)
    calc
      _ = P^4 := by rw [hb];ring
      _ = _ := by rw [dp]; unfold O G;ring
  · rw [←hz] at dp
    have n : (delta S)^2*(S.Q2.comp (X^2))≠0 := dp ▸ pow_ne_zero 4 np
    have dg := congrArg natDegree dp
    rw [natDegree_pow,natDegree_mul (left_ne_zero_of_mul n) (right_ne_zero_of_mul n),
      natDegree_pow,natDegree_comp_X_sq,hb,natDegree_mul gon bn] at dg
    unfold O G at dg
    rw [natDegree_mul (loc_nonzero _) (loc_nonzero _),loc_deg,loc_deg] at dg
    have sf := syz_degree S
    norm_num [wY] at sf
    have ls := loc_sum S
    rw [loc_deg];omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthNum47

-- Source unit FourthTwin47.lean
section UnitOfFourthTwin47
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


theorem loc_nonlow_P47 (S : KerD45Syzygy D) :
    (loc (highPlaneSites S))^4 * (loc (off S))^2 ∣ S.P0.comp (X^2) := by
  let G := highPlaneSites S
  let O := off S
  let w (i : I) := (if i∈O then 2 else 0)+(if i∈G then 4 else 0)
  have he : (∏ i : I, (X-C (BinaryIRSProfile.domain i))^w i) =
      (loc G)^4*(loc O)^2 := by
    have ofil : Finset.univ.filter (fun i => i∈O) = O := by ext; simp
    have gfil : Finset.univ.filter (fun i => i∈G) = G := by ext; simp
    simp only [w,pow_add,Finset.prod_mul_distrib]
    have pi (x : K[X]) (h : Prop) [Decidable h] (k : ℕ) :
        x ^ (if h then k else 0) = (if h then x^k else 1) := by split <;> simp
    simp only [pi]
    rw [← Finset.prod_filter, ← Finset.prod_filter, ofil, gfil, Finset.prod_pow, Finset.prod_pow]
    unfold loc;ring
  rw [←he]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    apply IsCoprime.pow
    let x := BinaryIRSProfile.domain i
    let y := BinaryIRSProfile.domain j
    have hn : y-x≠0 := sub_ne_zero.mpr (fun h => hij (BinaryIRSProfile.domain.injective h.symm))
    refine ⟨C (y-x)⁻¹, -C (y-x)⁻¹, ?_⟩
    change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
    calc
      _ = C (y-x)⁻¹*C (y-x) := by rw [map_sub]; ring
      _ = 1 := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  intro i _
  by_cases out : i∈O
  · obtain ⟨hi,hn⟩ := (Finset.mem_filter.mp out).2
    have ng : i∉G := fun h => hn (Finset.mem_filter.mp h).1
    have no : ¬S.isU0 i := fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have d := (pow_dvd_comp_X_sq_iff _ _ _).mpr (S.pow_dvd_P0_U1 i no)
    apply (pow_dvd_pow _ _).trans d
    simp [w,out,ng]
    split_ifs <;> omega
  by_cases inn : i∈G
  · have hi := (Finset.mem_filter.mp inn).2
    have d := (pow_dvd_comp_X_sq_iff _ _ _).mpr (S.pow_dvd_P0_U0 i (Finset.mem_filter.mp (Finset.mem_filter.mp inn).1).2)
    apply (pow_dvd_pow _ _).trans d
    simp [w,out,inn]
    split_ifs <;> omega
  simp [w,out,inn]


theorem split_Q47 (S : KerD45Syzygy D) (p q r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    ∃ C0 : K[X], C0≠0 ∧ p^2+q*r=delta S*loc (highPlaneSites S)^2*loc (off S)^4*C0 ∧
      C0.natDegree + (delta S).natDegree + 2*(loc (off S)).natDegree + over47 S + 5 ≤
          2*cost D + 2*(loc (low D)).natDegree := by
  obtain ⟨ab,ac,bc⟩ := native_Wronskians S
  have hh : (p^2+q*r)^2=(delta S)^2*S.Q2.comp (X^2) := by
    rw [add_pow_char _ _ 2,mul_pow,p2,q2,r2,ab,ac,bc]
    unfold delta KerD45Syzygy.Q2
    rw [add_comp,mul_comp,pow_comp]
    ring
  have dn := delta_nonzero S
  have Qn : S.Q2.comp (X^2) ≠ 0 := mt (comp_X_sq_eq_zero_iff _).mp S.Q2_ne_zero
  have kn : p^2+q*r ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2≠0)] at hh
    exact mul_ne_zero (pow_ne_zero _ dn) Qn hh.symm
  obtain ⟨B,hb⟩ := loc_nonlow S
  have div : delta S*loc (highPlaneSites S)^2*loc (off S)^4 ∣ p^2+q*r := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
    use B
    rw [hh,hb]
    ring
  obtain ⟨C0,hc⟩ := div
  have cn := right_ne_zero_of_mul (hc ▸ kn : delta S*loc (highPlaneSites S)^2*loc (off S)^4*C0 ≠ 0)
  refine ⟨C0,cn,hc,?_⟩
  have h := congrArg natDegree hh
  have g := loc_nonzero (highPlaneSites S)
  have o := loc_nonzero (off S)
  rw [hc,natDegree_pow,natDegree_mul (mul_ne_zero (mul_ne_zero dn (pow_ne_zero _ g)) (pow_ne_zero _ o)) cn,
    natDegree_mul (mul_ne_zero dn (pow_ne_zero _ g)) (pow_ne_zero _ o),
    natDegree_mul dn (pow_ne_zero _ g), natDegree_pow,natDegree_pow,
    natDegree_mul (pow_ne_zero _ dn) Qn, natDegree_pow,natDegree_comp_X_sq,loc_deg,loc_deg] at h
  have ls := loc_sum S
  have sf := syz_degree S
  norm_num [wY] at sf
  rw [loc_deg,loc_deg];omega

theorem upper_R47 (S : KerD45Syzygy D) (q : K[X]) (q2 : q^2=(D.gj 2*D.gj 1).derivative) :
    (q^2*S.R).natDegree ≤ (delta S).natDegree+3*wY+2*cost D := by
  have h1 := syzygy_derivative S 1
  have h2 := syzygy_derivative S 2
  rw [derivative_mul] at h1 h2
  have eq : q^2*S.R = delta S * (D.gj 2*(D.Pj 1).comp (X^2)+D.gj 1*(D.Pj 2).comp (X^2)) := by
    rw [q2,derivative_mul]; unfold delta
    linear_combination D.gj 2*h1+D.gj 1*h2-CharTwo.two_eq_zero (R:=K[X])*D.gj 2*D.gj 1*S.R.derivative
  rw [eq]
  have aa := degABC D
  have lo := D.hWF_lo
  have a1 := D.two_mul_natDegree_Pj_le 1
  have a2 := D.two_mul_natDegree_Pj_le 2
  norm_num at a1 a2
  apply natDegree_mul_le.trans
  rw [add_assoc]
  refine Nat.add_le_add le_rfl ?_
  apply (natDegree_add_le _ _).trans
  apply max_le <;> apply natDegree_mul_le.trans <;> rw [natDegree_comp_X_sq] <;> unfold cost at * <;> omega

theorem split_A47 (S : KerD45Syzygy D) (q r Δ : K[X]) (p0 : S.P0≠0)
    (dd : Δ^2=delta S) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    ∃ Z0 : K[X], Z0≠0 ∧ r*(delta S)^2+q*S.R^2=Δ*loc (highPlaneSites S)^2*loc (off S)*Z0 ∧
      2*Z0.natDegree + 2097158 ≤ 2*cost D + 3*((delta S).natDegree + over47 S) +
        4*(loc (low D)).natDegree + 2*(loc (off S)).natDegree := by
  obtain ⟨ab,ac,bc⟩ := native_Wronskians S
  have hh : (r*(delta S)^2+q*S.R^2)^2=delta S*S.P0.comp (X^2) := by
    rw [add_pow_char _ _ 2,mul_pow,mul_pow,q2,r2,ab,bc,native_P0_comp]
    unfold delta;ring
  have dn := delta_nonzero S
  have Δn : Δ ≠ 0 := by
    intro h; apply dn
    rw [←dd,h,zero_pow (by decide : 2≠0)]
  have pn : S.P0.comp (X^2) ≠ 0 := mt (comp_X_sq_eq_zero_iff _).mp p0
  have an : r*(delta S)^2+q*S.R^2≠0 := by
    intro h
    rw [h,zero_pow (by decide : 2≠0)] at hh
    exact mul_ne_zero dn pn hh.symm
  obtain ⟨B,hb⟩ := loc_nonlow_P47 S
  have div : Δ*loc (highPlaneSites S)^2*loc (off S) ∣ r*(delta S)^2+q*S.R^2 := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
    use B
    rw [hh,hb,←dd]
    ring
  obtain ⟨Z0,hz⟩ := div
  have zn := right_ne_zero_of_mul (hz ▸ an : Δ*loc (highPlaneSites S)^2*loc (off S)*Z0 ≠ 0)
  refine ⟨Z0,zn,hz,?_⟩
  have a1 : 2*(r*(delta S)^2).natDegree ≤ 6*wY+2*cost D+4*(delta S).natDegree := by
    have d := natDegree_mul_le (p:=r) (q:=(delta S)^2)
    rw [natDegree_pow] at d
    have e : (r^2).natDegree ≤ (D.gj 1).natDegree+(D.gj 0).natDegree := by
      rw [r2]
      exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
    rw [natDegree_pow] at e
    have aa := degABC D
    omega
  have a2 : 2*(q*S.R^2).natDegree ≤ 6*wY+2*cost D+4*(delta S).natDegree+3*over47 S := by
    have eq : (q*S.R^2)^2=(q^2*S.R)*S.R^3 := by ring
    have d := natDegree_mul_le (p:=q^2*S.R) (q:=S.R^3)
    rw [←eq,natDegree_pow,natDegree_pow] at d
    have c := upper_R47 S q q2
    unfold over47
    omega
  have h := natDegree_add_le (r*(delta S)^2) (q*S.R^2)
  have g := loc_nonzero (highPlaneSites S)
  have o := loc_nonzero (off S)
  rw [hz,natDegree_mul (mul_ne_zero (mul_ne_zero Δn (pow_ne_zero _ g)) o) zn,
    natDegree_mul (mul_ne_zero Δn (pow_ne_zero _ g)) o,
    natDegree_mul Δn (pow_ne_zero _ g), natDegree_pow,loc_deg,loc_deg] at h
  have d2 := congrArg natDegree dd
  rw [natDegree_pow] at d2
  have ls := loc_sum S
  norm_num [wY] at a1 a2
  rw [loc_deg,loc_deg];omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthTwin47

-- Source unit FourthHIdentity47.lean
section UnitOfFourthHIdentity47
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

private theorem L_cube47 (a κ J : K[X]) :
    L κ (a^3 * J) = a * op a κ J := by
  unfold L op
  rw [show a^3 = a^2*a by ring]
  simp only [hasse2_mul, hasse2_square, derivative_mul, derivative_square, zero_mul, zero_add]
  ring

theorem L_sq47 (κ M f g : K[X]) (mh : hasseDeriv 2 M=κ*M.derivative) :
    L κ (f^2+M*g^2)=f.derivative^2+M*g.derivative^2 := by
  unfold L
  simp only [map_add,hasse2_mul,hasse2_square,derivative_mul,derivative_square,mh,
    zero_mul,mul_zero,zero_add,add_zero]
  linear_combination κ*M.derivative*g^2*CharTwo.two_eq_zero (R:=K[X])

theorem L_left47 (κ M a b c δ R Q : K[X]) (μ : K)
    (mh : hasseDeriv 2 M=κ*M.derivative) (dd : δ.derivative=0) :
    L κ (C μ*a^3*M*polyF a b c δ R*Q^4) =
      C μ * Q^4 * δ^2 * a * op a κ (M*(b*R^2+c*δ^2)) := by
  rw [show C μ*a^3*M*polyF a b c δ R*Q^4 = a^3*((C μ*Q^4)*(M*polyF a b c δ R)) by ring,
    L_cube47,op_mul_flat _ _ _ _ (by simp [derivative_mul,derivative_fourth]) (by
      simp [hasse2_mul,hasseDeriv_C,hasse2_fourth]),
    show M * polyF a b c δ R = δ^2 * (M*(b*R^2+c*δ^2)) + R^4*(a*M) by unfold polyF;ring,
    op_add,op_mul_flat _ _ _ _ (derivative_square _) (by rw [hasse2_square,dd];simp),
    op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _), op_aM _ _ _ mh]
  ring

theorem middle_g47 (M a b q m lo : K[X]) (μ : K) (md : M.derivative=C μ)
    (mm : b*lo^2 = M*m) (q2 : q^2=(a*b).derivative) :
    ∃ g : K[X], g^2=(a*m).derivative ∧ (q*lo)^2=C μ*a*m+M*g^2 := by
  obtain ⟨g,hg⟩ := (derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (a*m))
  refine ⟨g,hg.symm,?_⟩
  have eq := congrArg derivative (show a*b*lo^2=M*(a*m) by rw [mul_assoc,mm];ring)
  rw [derivative_mul,derivative_square,mul_zero,add_zero,←q2,derivative_mul,md,hg] at eq
  rw [mul_pow,eq,mul_assoc (C μ)]

theorem norm_id47 (a M m Q g G O lo δ B b c R : K[X]) (μ : K)
    (sm : M=lo*O*G) (qq : Q^2=C μ*a*m+M*g^2)
    (ff : Q^2*polyF a b c δ R=M*m*δ^4*(O*G*B)^2) :
    C μ*a^3*M*polyF a b c δ R*Q^4 =
    ((δ*O*G*Q)^2 * (a*lo*B))^2 + M*((δ*O*G)^2 * (a*lo*B*g*Q))^2 := by
  have qt : C μ*a*m = Q^2+M*g^2 := by rw [qq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  calc
    _ = C μ*a^3*M*Q^2*(Q^2*polyF a b c δ R) := by ring
    _ = (C μ*a*m) * a^2*M^2*δ^4*(O*G*B)^2*Q^2 := by rw [ff];ring
    _ = _ := by rw [qt,sm];ring

noncomputable def flatH (δ O a lo B : K[X]) : K[X] := δ * O^2 * (a*lo*B).derivative
noncomputable def flatJ (δ O a lo B g Q : K[X]) : K[X] := δ * O^2 * (a*lo*B*g*Q).derivative

theorem h_order47 (κ M a b c δ R Q E G O lo B g m : K[X]) (μ : K)
    (mh : hasseDeriv 2 M=κ*M.derivative) (dd : δ.derivative=0)
    (dn : δ≠0) (gn : G≠0) (sm : M=lo*O*G) (qq : Q^2=C μ*a*m+M*g^2)
    (ff : Q^2*polyF a b c δ R=M*m*δ^4*(O*G*B)^2)
    (oe : op a κ (M*(b*R^2+c*δ^2))=G^4*E) :
    C μ * a * E * Q^4 = Q^4*(flatH δ O a lo B)^2 + M*(flatJ δ O a lo B g Q)^2 := by
  have v := congrArg (L κ) (norm_id47 a M m Q g G O lo δ B b c R μ sm qq ff)
  rw [L_left47 _ _ _ _ _ _ _ _ _ mh dd,oe,L_sq47 _ _ _ _ mh,
    derivative_mul,derivative_square,zero_mul,zero_add] at v
  have fp (x y : K[X]) : (x^2*y).derivative=x^2*y.derivative := by
    rw [derivative_mul,derivative_square,zero_mul,zero_add]
  rw [fp] at v
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 4 gn))
  unfold flatH flatJ
  linear_combination v

theorem flatH_flat (δ O a lo B : K[X]) (dd : δ.derivative=0) :
    (flatH δ O a lo B).derivative=0 := by
  unfold flatH
  rw [derivative_mul,derivative_twice_zero,derivative_mul,dd,derivative_square]
  simp

theorem get_flatJ (M a Q H Jy E : K[X]) (μ : K) (mn : μ≠0)
    (md : M.derivative=C μ) (qn : Q≠0)
    (eq : C μ*a*E*Q^4=Q^4*H^2+M*Jy^2) (yd : Jy.derivative=0) :
    ∃ J : K[X], Jy=Q^2*J ∧ J^2=(a*E).derivative ∧
      J.derivative=0 ∧ C μ*a*E=H^2+M*J^2 := by
  have cn : C μ≠0 := C_ne_zero.mpr mn
  have e : (Q^2)^2*(a*E).derivative=Jy^2 := by
    rw [mul_assoc (C μ) a E] at eq
    have d := congrArg derivative eq
    simp only [map_add,derivative_mul,derivative_C,derivative_square,derivative_fourth,
      md,zero_mul,mul_zero,add_zero,zero_add] at d
    apply mul_left_cancel₀ cn
    rw [derivative_mul]
    linear_combination d
  have div := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
    (show (Q^2)^2 ∣ Jy^2 from ⟨_,e.symm⟩)
  obtain ⟨J,hj⟩ := div
  rw [hj,mul_pow] at e
  rw [hj,derivative_mul,derivative_square,zero_mul,zero_add] at yd
  refine ⟨J,hj,(mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 qn)) e).symm,
    (mul_eq_zero.mp yd).resolve_left (pow_ne_zero 2 qn),?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 4 qn)
  rw [eq,hj]
  ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthHIdentity47

-- Source unit FourthTwinBase47.lean
section UnitOfFourthTwinBase47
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

theorem polyFt (a b c δ R p q r : K[X]) (p2 : p^2=(a*c).derivative)
    (q2 : q^2=(a*b).derivative) (r2 : r^2=(b*c).derivative) :
    q^2*polyF a b c δ R=a*(r*δ^2+q*R^2)^2+b*δ^2*(p*δ+q*R)^2 := by
  have syz : a*r^2+c*q^2=b*p^2 := by
    rw [p2,q2,r2,derivative_mul,derivative_mul,derivative_mul]
    linear_combination (b.derivative*a*c)*CharTwo.two_eq_zero (R:=K[X])
  unfold polyF
  rw [add_pow_char _ _ 2,add_pow_char _ _ 2]
  linear_combination δ^4*syz - a*r^2*δ^4*CharTwo.two_eq_zero (R:=K[X])

theorem delta_qq (S : KerD45Syzygy D) (q Δ : K[X])
    (dd : Δ^2=delta S) (q2 : q^2=(D.gj 2*D.gj 1).derivative) : Δ ∣ q := by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp
  rw [dd,q2,(native_Wronskians S).1]
  exact dvd_mul_right _ _

theorem loc_sq (A : Finset I) (P : K[X]) (h : loc A ∣ P^2) : loc A ∣ P := by
  rw [←pow_one (loc A)]
  apply loc_dvd_pow
  intro i hi
  rw [pow_one]
  have v := dvd_iff_isRoot.mp ((loc_factor i A hi).trans h)
  rw [IsRoot,eval_pow] at v
  exact dvd_iff_isRoot.mpr (sq_eq_zero_iff.mp v)

theorem split_B47 (Δ δ G p q q1 r R C0 Z0 : K[X]) (A : Finset I)
    (dn : Δ≠0) (gn : G≠0) (dd : Δ^2=δ) (dq : q=Δ*q1)
    (kz : p^2+q*r=δ*G^2*loc A^4*C0)
    (az : r*δ^2+q*R^2=Δ*G^2*loc A*Z0) :
    ∃ B : K[X], p*δ+q*R=Δ*G*loc A*B ∧ loc A*B^2=q1*Z0+δ^2*loc A^3*C0 := by
  have t : (p*δ+q*R)^2=(Δ*G)^2*(loc A*(q1*Z0+δ^2*loc A^3*C0)) := by
    calc
      _ = q*(r*δ^2+q*R^2)+δ^2*(p^2+q*r) := by
        rw [add_pow_char _ _ 2]
        linear_combination -q*r*δ^2*CharTwo.two_eq_zero (R:=K[X])
      _ = _ := by rw [az,kz,dq,←dd];ring
  have div : Δ*G ∣ p*δ+q*R :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2≠0)).mp ⟨_,t⟩
  obtain ⟨V,hv⟩ := div
  rw [hv,mul_pow] at t
  have tv := mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero dn gn)) t
  obtain ⟨B,hb⟩ := loc_sq A V ⟨_,tv⟩
  refine ⟨B,by rw [hv,hb];ring,?_⟩
  apply mul_left_cancel₀ (loc_nonzero A)
  rw [←tv,hb];ring

theorem split_C47 (Δ δ G p q q1 r R C0 Z0 : K[X]) (A : Finset I)
    (dn : Δ≠0) (gn : G≠0) (dd : Δ^2=δ) (dq : q=Δ*q1)
    (kz : p^2+q*r=δ*G^2*loc A^4*C0)
    (az : r*δ^2+q*R^2=Δ*G^2*loc A*Z0) (O L : K[X]) (ho : O=loc A) :
    (q*L*Δ*L*O*Z0).derivative=δ^3*L^2*O^4*C0.derivative := by
  obtain ⟨B,_,eq⟩ := split_B47 Δ δ G p q q1 r R C0 Z0 A dn gn dd dq kz az
  have hv : q*L*Δ*L*O*Z0 = (Δ*L*O*B)^2+(Δ^3*L*O^2)^2*C0 := by
    rw [dq,ho]
    rw [←dd] at eq
    linear_combination -Δ^2*L^2*loc A*eq-Δ^6*L^2*loc A^4*C0*CharTwo.two_eq_zero (R:=K[X])
  rw [hv,map_add,derivative_square,derivative_mul,derivative_square,←dd]
  ring

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthTwinBase47

-- Source unit FourthTwinFlat47.lean
section UnitOfFourthTwinFlat47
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



/-- Pair the plane and determinant factorizations before the second Hasse operation.
The first square of the shifted minor drops out when differentiated. -/
theorem twin_norm_id47 (M a b c δ R q Q q1 G O lo B g m Δ C0 Z0 : K[X]) (μ γ : K)
    (mg : γ^2=μ) (dd : Δ^2=δ) (sm : M=lo*O*G) (mm : b*lo^2=M*m)
    (ql : Q=q*lo) (qd : q=Δ*q1) (qq : Q^2=C μ*a*m+M*g^2)
    (zz : O*B^2=q1*Z0+δ^2*O^3*C0)
    (ff : q^2*polyF a b c δ R=a*(Δ*G^2*O*Z0)^2+b*δ^2*(Δ*G*O*B)^2) :
    C μ*a^3*M*polyF a b c δ R*Q^4 =
    (G^2*δ*(Q*O)^2*(a*Δ*lo*B))^2 +
    M*(G^2*δ*(C γ*a^2*lo^2*(O^2*B^2+δ^2*O^4*C0)+(a*g*O^2*Δ*lo*B*Q)))^2 := by
  have qt : C μ*a*m=Q^2+M*g^2 := by rw [qq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have z : O^2*B^2+δ^2*O^4*C0=O*q1*Z0 := by
    have d : q1*Z0=O*B^2+δ^2*O^3*C0 := by rw [zz,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    linear_combination -O*d
  have eq : Q^2*polyF a b c δ R =
      lo^2*a*(Δ*G^2*O*Z0)^2+M*m*δ^2*(Δ*G*O*B)^2 := by
    rw [ql,mul_pow,←mm]
    linear_combination lo^2*ff
  have hγ : (C γ)^2=C μ := by rw [←map_pow,mg]
  have hq : Q=Δ*q1*lo := by rw [ql,qd]
  have split : C μ*a^4*lo^2*(Δ*G^2*O*Z0)^2*Q^2 =
       (G^2*δ)^2*(C γ*a^2*lo^2*(O*q1*Z0))^2 := by
    rw [hq,←dd]
    linear_combination -((G^2*Δ^2)^2*(a^2*lo^2*(O*q1*Z0))^2)*hγ
  rw [z,mul_pow (G^2*δ),add_pow_char _ _ 2]
  calc
    _ = C μ*a^3*M*Q^2*(Q^2*polyF a b c δ R) := by ring
    _ = M*(C μ*a^4*lo^2*(Δ*G^2*O*Z0)^2*Q^2) +
      (C μ*a*m)*a^2*M^2*Q^2*δ^2*(Δ*G*O*B)^2 := by rw [eq]; ring
    _ = _ := by rw [split,qt,sm];ring

theorem twin_flat47 (κ M a b c δ R q Q q1 E G O lo B g m Δ C0 Z0 : K[X]) (μ γ : K)
    (mn : μ≠0) (md : M.derivative=C μ) (mh : hasseDeriv 2 M=κ*M.derivative)
    (mg : γ^2=μ) (dd : Δ^2=δ) (dn : δ≠0) (gn : G≠0) (qn : Q≠0) (sm : M=lo*O*G)
    (mm : b*lo^2=M*m) (ql : Q=q*lo) (qd : q=Δ*q1) (qq : Q^2=C μ*a*m+M*g^2)
    (zz : O*B^2=q1*Z0+δ^2*O^3*C0)
    (ff : q^2*polyF a b c δ R=a*(Δ*G^2*O*Z0)^2+b*δ^2*(Δ*G*O*B)^2)
    (oe : op a κ (M*(b*R^2+c*δ^2))=G^4*E) :
    ∃ J : K[X], C γ*a^2*δ^2*lo^2*O^4*C0.derivative+(a*g*O^2*Δ*lo*B*Q).derivative=Q^2*J ∧
      J^2=(a*E).derivative ∧ J.derivative=0 ∧
      C μ*a*E=(O^2*(a*Δ*lo*B).derivative)^2+M*J^2 := by
  let V := C γ*a^2*lo^2*(O^2*B^2+δ^2*O^4*C0)+(a*g*O^2*Δ*lo*B*Q)
  have vd : V.derivative=C γ*a^2*δ^2*lo^2*O^4*C0.derivative+(a*g*O^2*Δ*lo*B*Q).derivative := by
    unfold V
    rw [map_add, derivative_mul,map_add]
    have h : (C γ*a^2*lo^2).derivative=0 := by simp [derivative_mul,derivative_square]
    have h' : (O^2*B^2).derivative=0 := by simp [derivative_mul,derivative_square]
    rw [h,h',derivative_mul,
      show (δ^2*O^4).derivative=0 by simp [derivative_mul,derivative_square,derivative_fourth]]
    ring
  rw [←vd]
  refine get_flatJ _ _ _ _ _ _ _ mn md qn ?_ (derivative_twice_zero V)
  have v := congrArg (L κ) (twin_norm_id47 M a b c δ R q Q q1 G O lo B g m Δ C0 Z0 μ γ
    mg dd sm mm ql qd qq zz ff)
  have dd' : δ.derivative=0 := by rw [←dd,derivative_square]
  have fp (x : K[X]) : (G^2*δ*x).derivative=G^2*δ*x.derivative := by
    rw [derivative_mul, derivative_mul,derivative_square,dd',zero_mul,mul_zero,add_zero,zero_mul,zero_add]
  have fp2 (x : K[X]) : (G^2*δ*(Q*O)^2*x).derivative=G^2*δ*(Q*O)^2*x.derivative := by
    rw [derivative_mul,fp,derivative_square,mul_zero,zero_mul,zero_add]
  rw [L_left47 _ _ _ _ _ _ _ _ _ mh dd',oe,L_sq47 _ _ _ _ mh,fp2,fp] at v
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 4 gn))
  unfold V
  linear_combination v

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthTwinFlat47

-- Source unit FourthTwinFrame47.lean
section UnitOfFourthTwinFrame47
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
structure Twin {D : KerD45Data} (S : KerD45Syzygy D) where
  μ : K
  γ : K
  κ : K[X]
  E : K[X]
  B : K[X]
  p : K[X]
  q : K[X]
  r : K[X]
  m : K[X]
  g : K[X]
  J : K[X]
  Δ : K[X]
  q1 : K[X]
  C0 : K[X]
  Z0 : K[X]
  mn : μ ≠ 0
  mg : γ^2=μ
  md : Ndom.derivative=C μ
  mh : hasseDeriv 2 Ndom=κ*Ndom.derivative
  kd : κ.natDegree≤0
  en : E≠0
  oe : OpSite S κ = loc (highPlaneSites S)^4*E
  q2 : q^2=(D.gj 2*D.gj 1).derivative
  p2 : p^2=(D.gj 2*D.gj 0).derivative
  r2 : r^2=(D.gj 1*D.gj 0).derivative
  p0 : S.P0≠0
  qn : q≠0
  m0 : m≠0
  mm : D.gj 1*loc (low D)^2=Ndom*m
  gg : g^2=(D.gj 2*m).derivative
  qq : (q*loc (low D))^2=C μ*D.gj 2*m+Ndom*g^2
  dd : Δ^2=delta S
  dn : Δ≠0
  qd : q=Δ*q1
  cn : C0≠0
  ck : p^2+q*r=delta S*loc (highPlaneSites S)^2*loc (off S)^4*C0
  cd : C0.natDegree + (delta S).natDegree + 2*(loc (off S)).natDegree + over47 S + 5 ≤
          2*cost D + 2*(loc (low D)).natDegree
  zn : Z0≠0
  za : r*(delta S)^2+q*S.R^2=Δ*loc (highPlaneSites S)^2*loc (off S)*Z0
  zd : 2*Z0.natDegree + 2097158 ≤ 2*cost D + 3*((delta S).natDegree + over47 S) +
        4*(loc (low D)).natDegree + 2*(loc (off S)).natDegree
  by0 : p*delta S+q*S.R=Δ*loc (highPlaneSites S)*loc (off S)*B
  bz : loc (off S)*B^2=q1*Z0+(delta S)^2*loc (off S)^3*C0
  jq : C γ*(D.gj 2)^2*(delta S)^2*loc (low D)^2*loc (off S)^4*C0.derivative+
      (D.gj 2*g*loc (off S)^2*Δ*loc (low D)*B*(q*loc (low D))).derivative=(q*loc (low D))^2*J
  js : J^2=(D.gj 2*E).derivative
  jd : J.derivative=0
  hj : C μ*D.gj 2*E=(loc (off S)^2*(D.gj 2*Δ*loc (low D)*B).derivative)^2+Ndom*J^2
  cap : Caps (cost D) (loc (low D)).natDegree D.n3 (delta S).natDegree
      (loc (off S)).natDegree (over47 S) E.natDegree
  slack : (E.natDegree:ℤ) ≤ 2*((D.gj 2).natDegree:ℤ)+cost D-2097156+
      2*((delta S).natDegree+2*(((loc (low D)).natDegree:ℤ)+(loc (off S)).natDegree)+over47 S)

namespace Twin
variable {S : KerD45Syzygy D} (f : Twin S)

noncomputable def H := loc (off S)^2*(D.gj 2*f.Δ*loc (low D)*f.B).derivative
noncomputable def Q := f.q*loc (low D)
noncomputable def K0 := (f.g*f.Q).derivative
noncomputable def P := f.g*f.H+f.Q*f.J
noncomputable def «Y» := f.Δ*loc (low D)*loc (off S)*f.Z0
noncomputable def L0 := (f.g*f.Y).derivative
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthTwinFrame47

-- Source unit FourthTwinWr47.lean
section UnitOfFourthTwinWr47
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
variable {S : KerD45Syzygy D} (f : Twin S)

theorem nQ : f.Q≠0 := mul_ne_zero f.qn (loc_nonzero _)

theorem Qsq : f.Q^2=C f.μ*D.gj 2*f.m+Ndom*f.g^2 := f.qq

theorem Hsq : C f.μ*D.gj 2*f.E=f.H^2+Ndom*f.J^2 := f.hj

theorem Hflat : f.H.derivative=0 := by
  rw [H,derivative_mul,derivative_square,derivative_twice_zero]
  ring

theorem PQ : f.Q*f.P=D.gj 2*loc (off S)^2*f.Δ*loc (low D)*f.B*f.K0+
      C f.γ*(D.gj 2)^2*(delta S)^2*loc (low D)^2*loc (off S)^4*f.C0.derivative := by
  let W := D.gj 2*f.Δ*loc (low D)*f.B
  have v := f.jq
  rw [show D.gj 2*f.g*loc (off S)^2*f.Δ*loc (low D)*f.B*(f.q*loc (low D))=
      loc (off S)^2*(W*(f.g*f.Q)) by unfold W Q;ring,
    derivative_mul,derivative_square,zero_mul,zero_add,derivative_mul] at v
  change _+loc (off S)^2*(W.derivative*(f.g*f.Q)+W*f.K0)=f.Q^2*f.J at v
  have u : f.H=loc (off S)^2*W.derivative := rfl
  rw [P,u]
  unfold W at v ⊢
  linear_combination -v + loc (off S)^2*(D.gj 2*f.Δ*loc (low D)*f.B).derivative*
    (f.g*f.Q)*CharTwo.two_eq_zero (R:=K[X])

theorem YQ : (f.Q*f.Y).derivative=(delta S)^3*loc (low D)^2*loc (off S)^4*f.C0.derivative := by
  rw [show f.Q*f.Y = f.q*loc (low D)*f.Δ*loc (low D)*loc (off S)*f.Z0 by unfold Q «Y»;ring]
  exact split_C47 _ _ _ _ _ _ _ _ _ _ _ f.dn (loc_nonzero _) f.dd f.qd f.ck f.za _ _ rfl

theorem YK : f.K0*f.Y+f.Q*f.L0=f.g*(f.Q*f.Y).derivative := by
  rw [K0,L0,derivative_mul,derivative_mul,derivative_mul]
  linear_combination f.g.derivative*f.Q*f.Y*CharTwo.two_eq_zero (R:=K[X])

theorem Psq : f.P^2=C f.μ*(D.gj 2)^2*(f.m*f.E).derivative := by
  rw [P,add_pow_char _ _ 2,mul_pow,mul_pow,f.Qsq]
  have z : f.g^2*f.E+f.m*f.J^2=D.gj 2*(f.m*f.E).derivative := by
    rw [f.gg,f.js,derivative_mul,derivative_mul,derivative_mul]
    linear_combination (D.gj 2).derivative*f.m*f.E*CharTwo.two_eq_zero (R:=K[X])
  linear_combination -f.g^2*f.Hsq + C f.μ*D.gj 2*z
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthTwinWr47

-- Source unit FourthFrame47.lean
section UnitOfFourthFrame47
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


structure Frame {D : KerD45Data} (S : KerD45Syzygy D) where
  μ : K
  κ : K[X]
  E : K[X]
  P : K[X]
  B : K[X]
  p : K[X]
  q : K[X]
  r : K[X]
  mn : μ ≠ 0
  md : Ndom.derivative=C μ
  mh : hasseDeriv 2 Ndom=κ*Ndom.derivative
  kd : κ.natDegree≤0
  en : E≠0
  oe : OpSite S κ = loc (highPlaneSites S)^4*E
  q2 : q^2=(D.gj 2*D.gj 1).derivative
  p2 : p^2=(D.gj 2*D.gj 0).derivative
  r2 : r^2=(D.gj 1*D.gj 0).derivative
  pn : P≠0
  pz : P^2=p^2+q*r
  rz : r*(delta S)^2=q*S.R^2
  qz : q*S.R=delta S*(P+p)
  bn : B≠0
  pe : P=loc (off S)*loc (highPlaneSites S)*B
  bd : delta S * (loc (off S))^2 ∣ B^2
  bh : 2*B.natDegree+5+over47 S≤2*cost D+2*(loc (low D)).natDegree
  cap : Caps (cost D) (loc (low D)).natDegree D.n3 (delta S).natDegree
      (loc (off S)).natDegree (over47 S) E.natDegree
  slack : (E.natDegree:ℤ) ≤ 2*((D.gj 2).natDegree:ℤ)+cost D-2097156+
      2*((delta S).natDegree+2*(((loc (low D)).natDegree:ℤ)+(loc (off S)).natDegree)+over47 S)

theorem frame47 (S : KerD45Syzygy D) (p q r κ : K[X])
    (p0 : S.P0=0) (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (sh : 1000*cost D+1310*(D.n0+D.n1) ≤ 300469000+1195*D.n3)
    (mh : hasseDeriv 2 Ndom=κ*Ndom.derivative) (kd : κ.natDegree≤0)
    (ne : OpSite S κ≠0) : Nonempty (Frame S) := by
  obtain ⟨md,mn,_⟩ := locator_structure
  obtain ⟨E,en,oe,eh⟩ := get_residual S κ mh ne
  obtain ⟨cap,slack⟩ := residual_caps S κ E kd en oe eh sh
  obtain ⟨P,pn,pz,dp,rz,qz⟩ := syz_num S p q r p0 p2 q2 r2
  obtain ⟨B,bn,pe,bd,bh⟩ := split_num S P pn dp
  exact ⟨⟨_,κ,E,P,B,p,q,r,mn,md,mh,kd,en,oe,q2,p2,r2,pn,pz,rz,qz,bn,pe,bd,bh,cap,slack⟩⟩

namespace Frame
variable {S : KerD45Syzygy D} (f : Frame S)

noncomputable def H := flatH (delta S) (loc (off S)) (D.gj 2) (loc (low D)) f.B
noncomputable def Q := f.q*loc (low D)
noncomputable def Yj (g : K[X]) :=
  flatJ (delta S) (loc (off S)) (D.gj 2) (loc (low D)) f.B g f.Q

theorem hdiv : delta S*(loc (off S))^2 ∣ f.H := dvd_mul_right _ _

theorem hflat : f.H.derivative=0 :=
  flatH_flat _ _ _ _ _ (derivative_comp_square _)

theorem yflat (g : K[X]) : (f.Yj g).derivative=0 := by
  unfold Yj flatJ
  rw [derivative_mul,derivative_twice_zero,derivative_mul,derivative_square]
  unfold delta
  simp [derivative_comp_square]

theorem Pbd : 2*f.P.natDegree+5+over47 S≤2*cost D+2*2097152 := by
  have b := f.bh
  rw [loc_deg] at b
  rw [f.pe,natDegree_mul (mul_ne_zero (loc_nonzero _) (loc_nonzero _)) f.bn,
    natDegree_mul (loc_nonzero _) (loc_nonzero _),loc_deg,loc_deg]
  have h := loc_sum S
  omega

end Frame

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthFrame47

-- Source unit FourthZero47.lean
section UnitOfFourthZero47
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


theorem polyF_deg (a b c δ R : K[X]) (t T : ℕ)
    (an : a≠0) (db : b.natDegree≤ t+2*wY) (dc : c.natDegree≤ t+4*wY)
    (dr : R.natDegree=δ.natDegree+wY+T) (large : t< a.natDegree+2*T) :
    (polyF a b c δ R).natDegree = a.natDegree+4*R.natDegree := by
  have rn : R≠0 := by
    intro rn
    rw [rn,natDegree_zero] at dr
    norm_num [wY] at dr; omega
  have dh : (a*R^4).natDegree=a.natDegree+4*R.natDegree := by
    rw [natDegree_mul an (pow_ne_zero _ rn),natDegree_pow]
  have dl : (b*δ^2*R^2).natDegree < (a*R^4).natDegree := by
    refine natDegree_mul_le.trans_lt ?_
    have d := natDegree_mul_le (p:=b) (q:=δ^2)
    rw [natDegree_pow] at d
    rw [natDegree_pow]
    omega
  have dl2 : (c*δ^4).natDegree < (a*R^4).natDegree := by
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_pow]
    omega
  unfold polyF
  rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_add_eq_left_of_natDegree_lt dl]),
    natDegree_add_eq_left_of_natDegree_lt dl,dh]

namespace Frame
variable {S : KerD45Syzygy D} (f : Frame S)

theorem high_lost (hh : C f.μ*D.gj 2*f.E=f.H^2) :
    0 < over47 S ∧ cost D < (D.gj 2).natDegree+2*over47 S ∧
    3*2097152+2*cost D < 2*(D.gj 2).natDegree+4*wY+5*over47 S+5 := by
  have nz : C f.μ*D.gj 2*f.E ≠ 0 :=
    mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en
  have hn : f.H ≠ 0 := by intro h; rw [h,zero_pow (by decide)] at hh; exact nz hh
  have hd := natDegree_le_of_dvd f.hdiv hn
  rw [natDegree_mul (delta_nonzero _) (pow_ne_zero 2 (loc_nonzero _)),natDegree_pow] at hd
  have hh' := congrArg natDegree hh
  rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en,natDegree_mul
    (C_ne_zero.mpr f.mn) D.g2_ne_zero,natDegree_C,natDegree_pow] at hh'
  have r := f.cap.zeroG_large (a:=((D.gj 2).natDegree:ℤ)) (h:=(f.H.natDegree:ℤ))
    (by exact_mod_cast (degABC D).1) f.slack (by omega) (by omega)
  norm_num [wY]
  omega

theorem gzero_drop (hh : C f.μ*D.gj 2*f.E=f.H^2)
    (ff : C f.μ*D.gj 2*polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R =
      Ndom*(delta S)^4*f.P^2) : False := by
  obtain ⟨tover,large,contra⟩ := f.high_lost hh
  have dr : S.R.natDegree=(delta S).natDegree+wY+over47 S := by unfold over47 at *;omega
  have dg := polyF_deg _ _ _ _ _ (cost D) (over47 S) D.g2_ne_zero (degABC D).2.1 (degABC D).2.2 dr large
  let Fp := polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R
  have fn : Fp≠0 := by
    intro h; change Fp.natDegree=_ at dg
    rw [h,natDegree_zero] at dg;omega
  have nn : Ndom≠0 := by
    intro h
    have := locator_degree; rw [h,natDegree_zero] at this;omega
  have eq := congrArg natDegree ff
  rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) fn,
      natDegree_mul (C_ne_zero.mpr f.mn) D.g2_ne_zero,natDegree_C,
      natDegree_mul (mul_ne_zero nn (pow_ne_zero 4 (delta_nonzero S))) (pow_ne_zero 2 f.pn),
      natDegree_mul nn (pow_ne_zero 4 (delta_nonzero S)),locator_degree,natDegree_pow,natDegree_pow] at eq
  have ub := f.Pbd
  unfold Fp at eq
  omega

end Frame

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthZero47

-- Source unit FourthPanel47.lean
section UnitOfFourthPanel47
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


structure Panel {S : KerD45Syzygy D} (f : Frame S) where
  m : K[X]
  g : K[X]
  J : K[X]
  qn : f.q ≠ 0
  mn : m ≠ 0
  gn : g ≠ 0
  mm : D.gj 1*loc (low D)^2=Ndom*m
  gg : g^2=(D.gj 2*m).derivative
  qq : f.Q^2=C f.μ*D.gj 2*m+Ndom*g^2
  ff : f.Q^2*polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R=Ndom*m*(delta S)^4*f.P^2
  jy : f.Yj g=f.Q^2*J
  js : J^2=(D.gj 2*f.E).derivative
  jd : J.derivative=0
  hj : C f.μ*D.gj 2*f.E=f.H^2+Ndom*J^2

namespace Frame
variable {S : KerD45Syzygy D} (f : Frame S)

theorem panel_nonzero (b1 : D.gj 1≠0) (qn : f.q≠0) : Nonempty (Panel f) := by
  obtain ⟨m,mm⟩ := middle_m D
  have mn : m≠0 := by
    intro mz
    rw [mz,mul_zero] at mm
    exact mul_ne_zero b1 (pow_ne_zero 2 (loc_nonzero _)) mm
  obtain ⟨g,gg,qq⟩ := middle_g47 Ndom _ _ f.q m _ _ f.md mm f.q2
  have ff : f.Q^2*polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R=Ndom*m*(delta S)^4*f.P^2 := by
    rw [←mm,Q,mul_pow]
    have eq := polyF_id _ _ _ _ _ f.p _ _ _ f.p2 f.q2 f.r2 f.rz f.pz
    linear_combination loc (low D)^2*eq
  have id : C f.μ * D.gj 2 * f.E * f.Q^4 = f.Q^4*f.H^2+Ndom*(f.Yj g)^2 :=
    h_order47 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f.mh (derivative_comp_square _)
      (delta_nonzero S) (loc_nonzero _) (loc_split S) qq (by rw [←f.pe];exact ff) f.oe
  obtain ⟨J,jy,js,jd,hj⟩ := get_flatJ _ _ _ _ _ _ _ f.mn f.md
    (mul_ne_zero qn (loc_nonzero _)) id (f.yflat g)
  have gn : g ≠ 0 := by
    intro gz
    have jz : J = 0 := by
      have yz : f.Yj g=0 := by simp [gz,Yj,flatJ]
      rw [jy] at yz
      exact (mul_eq_zero.mp yz).resolve_left (pow_ne_zero 2 (mul_ne_zero qn (loc_nonzero _)))
    rw [jz,zero_pow (by decide),mul_zero,add_zero] at hj
    apply f.gzero_drop hj
    apply mul_right_cancel₀ mn
    change f.Q^2=_ at qq
    rw [gz,zero_pow (by decide),mul_zero,add_zero] at qq
    rw [qq] at ff
    linear_combination ff
  exact ⟨⟨m,g,J,qn,mn,gn,mm,gg,qq,ff,jy,js,jd,hj⟩⟩
end Frame

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthPanel47
