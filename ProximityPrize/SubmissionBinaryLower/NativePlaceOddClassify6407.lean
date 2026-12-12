import ProximityPrize.SubmissionBinaryLower.NativePlaceOddExterior6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceNormalize6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceBranch6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407HighThreeProfile
open B6407OrderOneProfile B6407TerminalResultant B6407P0Profile B6407ScaledShearPullback
open B6401ContactKerD
open B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5200

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The native type is determined by contact order and the actual slope
fibre. At order one the leading coefficient alone does not determine it. -/
noncomputable def nativeOddSite (D : KerD45Data) (i : I) : OddChargeSite :=
  if D.k i=0 then .zero else if D.k i=1 then
    if D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 then .finite else .tangent
  else if D.k i=2 then
    if (D.gj 2).eval (BinaryIRSProfile.domain i)=0 then .exceptionalTwo else .regularTwo
  else .three

theorem nativeOddSite_node (D : KerD45Data) (i : I) : (nativeOddSite D i).isNode=1 := by
  unfold nativeOddSite
  split_ifs <;> rfl

theorem nativeOddSite_contact (D : KerD45Data) (i : I) (small : D.k i≤3) :
    (nativeOddSite D i).contact=(D.k i : ℤ) := by
  unfold nativeOddSite
  split_ifs <;> simp only [OddChargeSite.contact] <;> omega

theorem slope_fibre_zero_iff_of_positive {D : KerD45Data} (i : I) (pos : 1≤D.k i) (small : D.k i≤4) :
    let x := BinaryIRSProfile.domain i
    D.f1.map (evalRingHom x)=0 ↔ (D.gj 2).eval x=0 ∧ (D.gj 1).eval x=0 := by
  dsimp only
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  have coeff2 : (D.f1.map (evalRingHom x)).coeff 2=(D.gj 1).eval x := by
    rw [coeff_map,D.f1_eq_sum,Fin.sum_univ_three]
    norm_num [coeff_add,coeff_C_mul_X_pow]
  have coeff4 : (D.f1.map (evalRingHom x)).coeff 4=(D.gj 2).eval x := by
    rw [coeff_map,D.f1_eq_sum,Fin.sum_univ_three]
    norm_num [coeff_add,coeff_C_mul_X_pow]
  constructor
  · intro fz
    rw [fz,coeff_zero] at coeff2 coeff4
    exact ⟨coeff4.symm,coeff2.symm⟩
  · rintro ⟨az,bz⟩
    have dv := native_horizontal_slope_contact_flat_lift (D := D) i small (C y)
      (by change (X-C x)^8 ∣ C y-C y; rw [sub_self]; exact dvd_zero _)
    have d : X-C x ∣ D.f1.eval (C y) := by
      rw [←pow_one (X-C x)]
      exact (pow_dvd_pow _ (by omega : 1≤2*D.k i-1)).trans dv
    have e := dvd_iff_isRoot.mp d
    change (D.f1.eval (C y)).eval x=0 at e
    have form : D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0 := by
      rw [D.f1_eq_sum,Fin.sum_univ_three]
      simp [eval_add,eval_mul,eval_C,eval_pow,eval_X]
      ring
    rw [form,eval_add,eval_add,eval_mul,eval_mul,az,bz,zero_mul,zero_mul,zero_add,zero_add] at e
    change (D.gj 0).eval (BinaryIRSProfile.domain i)=0 at e
    rw [D.f1_eq_sum,Fin.sum_univ_three]
    simp [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_C,Polynomial.coe_evalRingHom,az,bz,e]

theorem slope_fibre_zero_iff {D : KerD45Data} (i : I) (one : D.k i=1) :
    let x := BinaryIRSProfile.domain i
    D.f1.map (evalRingHom x)=0 ↔ (D.gj 2).eval x=0 ∧ (D.gj 1).eval x=0 :=
  slope_fibre_zero_iff_of_positive (D := D) i (by omega) (by omega)

theorem nativeOddSite_fibre {D : KerD45Data} (S : KerD45Syzygy D) (p0 : S.P0=0)
    (gate : 7*D.W_F+2097152+8 < 8*(D.n2+D.n3)+23*wY + min (8*D.n3) (D.W_F-5242874))
    (bn : D.gj 1≠0) (i : I) (small : D.k i≤3)
    (primitive : D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (liftY : K[X]) (lift : (X-C (BinaryIRSProfile.domain i))^8 ∣ liftY-C (D.y i))
    (hn : D.f1.eval liftY≠0) :
    let x := BinaryIRSProfile.domain i
    (nativeOddSite D i).fibre ((D.gj 2).rootMultiplicity x) ((D.gj 1).rootMultiplicity x)
      ((D.f1.eval liftY).rootMultiplicity x) := by
  dsimp only
  let x := BinaryIRSProfile.domain i
  unfold nativeOddSite
  split_ifs with h0 h1 hz h2 az
  · trivial
  · obtain ⟨a,b⟩ := (slope_fibre_zero_iff i h1).mp hz
    have A := (rootMultiplicity_pos D.g2_ne_zero).mpr a
    have B := (rootMultiplicity_pos bn).mpr b
    exact ⟨by exact_mod_cast A,by exact_mod_cast B⟩
  · have oneShape : (D.gj 2).rootMultiplicity x=0 ∨ (D.gj 1).rootMultiplicity x=0 := by
      by_cases h : (D.gj 1).eval x=0
      · have nz : (D.gj 2).eval x≠0 := fun z => hz ((slope_fibre_zero_iff i h1).mpr ⟨z,h⟩)
        exact Or.inl (rootMultiplicity_eq_zero nz)
      · exact Or.inr (rootMultiplicity_eq_zero h)
    have dv := order_one_double_of_zero_P0_nonzero_fibre S p0 i h1 hz
      (fun _ => native_fourth_normal_form_of_profile S gate)
    have dep := (le_rootMultiplicity_iff hn).mpr
      (native_slope_divisibility_of_flat_lift i 2 (by decide) liftY lift dv)
    exact ⟨oneShape.elim (fun z => Or.inl (by exact_mod_cast z))
      (fun z => Or.inr (by exact_mod_cast z)), by exact_mod_cast dep⟩
  · have A := (rootMultiplicity_pos D.g2_ne_zero).mpr az
    have B := (le_rootMultiplicity_iff bn).mpr (native_middle_contact (D := D) i)
    rw [h2] at B
    exact ⟨by exact_mod_cast A,by exact_mod_cast B⟩
  · change ((D.gj 2).rootMultiplicity x : ℤ)=0
    exact_mod_cast rootMultiplicity_eq_zero az
  · have three : D.k i=3 := by omega
    change ((D.gj 2).rootMultiplicity x : ℤ)=1
    exact_mod_cast (order_three_fibre i three (primitive three)).2.2.2

/-- Native zero-P₀ global 27-fold bound with its actual slope-fibre classes. -/
theorem native_zero_P0_global_odd_bound {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (bn : D.gj 1≠0)
    (small : ∀ i, D.k i≤3)
    (primitive : ∀ i, D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (highGate : 7*D.W_F+2097152+8 < 8*(D.n2+D.n3)+23*wY + min (8*D.n3) (D.W_F-5242874))
    (widthGate : D.W_F+1-5*wY+2*(D.n0+D.n1) < 433774) :
    27*((denominator (D.gj 2)).natDegree : ℤ) ≤
      7*((D.gj 2).natDegree : ℤ) + 2*((D.ResY.natDegree : ℤ) - ∑ i : I, (nativeOddSite D i).base) +
        10*((D.W_F-wY+1-fitLoad D : ℕ) : ℤ) + ∑ i : I, (nativeOddSite D i).allowance := by
  obtain ⟨p,q,r,qn,p2,q2,r2⟩ := native_wronskian_square_roots bn widthGate
  obtain ⟨T,rootK,tn,_,normalize,det⟩ := native_beta_determinant_of_profile S p0 highGate p q r p2 q2 r2
  apply native_global_odd_degree_charge D (nativeOddSite D)
  · intro i
    exact native_original_odd_charge S p0 i (nativeOddSite D i) (nativeOddSite_node D i)
      (nativeOddSite_contact D i (small i)) bn p q r qn T rootK tn p2 q2 r2 normalize det
      (nativeOddSite_fibre S p0 highGate bn i (small i) (primitive i))
  · exact native_exterior_odd_charge S p0 bn p q r qn T rootK tn p2 q2 r2 normalize det

noncomputable def nativeFiniteOneSites (D : KerD45Data) : Finset I :=
  Finset.univ.filter (fun i => D.k i=1 ∧ D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0)

noncomputable def nativeExceptionalTwoSites (D : KerD45Data) : Finset I :=
  Finset.univ.filter (fun i => D.k i=2 ∧ (D.gj 2).eval (BinaryIRSProfile.domain i)=0)

theorem nativeExceptionalTwoSites_fibre (D : KerD45Data) : nativeExceptionalTwoSites D=
    Finset.univ.filter (fun i => D.k i=2 ∧ D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0) := by
  ext i
  simp only [nativeExceptionalTwoSites,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨two,a⟩
    have b := native_middle_root_of_high_site (D := D) i (by omega)
    exact ⟨two,(slope_fibre_zero_iff_of_positive (D := D) i (by omega) (by omega)).mpr ⟨a,b⟩⟩
  · rintro ⟨two,fibre⟩
    exact ⟨two,((slope_fibre_zero_iff_of_positive (D := D) i (by omega) (by omega)).mp fibre).1⟩

theorem sum_nativeOddSite_base (D : KerD45Data) (small : ∀ i, D.k i≤3) :
    (∑ i : I, (nativeOddSite D i).base) = (D.n1 : ℤ)+11*D.n2+29*D.n3 := by
  have per (i : I) : (nativeOddSite D i).base = (resOrdU0 (D.k i) : ℤ) := by
    unfold nativeOddSite resOrdU0
    have h := small i
    split_ifs <;> simp only [OddChargeSite.base] <;> omega
  simp only [per, ← Nat.cast_sum, ← D.resOrdU0_sum]
  have nt : D.nt=0 := by
    unfold KerD45Data.nt
    exact Finset.sum_eq_zero (fun i _ => Nat.sub_eq_zero_of_le (small i))
  rw [nt,mul_zero,add_zero]
  push_cast
  ring

theorem sum_nativeOddSite_allowance (D : KerD45Data) (small : ∀ i, D.k i≤3) :
    (∑ i : I, (nativeOddSite D i).allowance) =
      20*(D.n0 : ℤ)-4*D.n1+16*(nativeFiniteOneSites D).card+
        16*(nativeExceptionalTwoSites D).card+20*D.n3 := by
  have per (i : I) : (nativeOddSite D i).allowance =
      (if D.k i=0 then (20 : ℤ) else 0)+(if D.k i=1 then -4 else 0)+
        (if i∈nativeFiniteOneSites D then 16 else 0)+
        (if i∈nativeExceptionalTwoSites D then 16 else 0)+(if 3≤D.k i then 20 else 0) := by
    have simpl (h0 : D.k i=0) : ¬ 3 ≤ D.k i := by omega
    by_cases h0 : D.k i=0
    · have h1 : D.k i≠1 := by omega
      have h2 : D.k i≠2 := by omega
      simp [nativeOddSite,nativeFiniteOneSites,nativeExceptionalTwoSites,OddChargeSite.allowance,
        h0,h1,h2,simpl h0]
    by_cases h1 : D.k i=1
    · have h2 : D.k i≠2 := by omega
      have h3 : ¬ 3 ≤ D.k i := by omega
      by_cases hz : D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0 <;>
        norm_num [nativeOddSite,nativeFiniteOneSites,nativeExceptionalTwoSites,OddChargeSite.allowance,
          h0,h1,h2,h3,hz]
    by_cases h2 : D.k i=2
    · have h3 : ¬ 3 ≤ D.k i := by omega
      by_cases az : (D.gj 2).eval (BinaryIRSProfile.domain i)=0 <;>
        simp [nativeOddSite,nativeFiniteOneSites,nativeExceptionalTwoSites,OddChargeSite.allowance,
          h0,h1,h2,h3,az]
    have h3 : 3 ≤ D.k i := by omega
    simp [nativeOddSite,nativeFiniteOneSites,nativeExceptionalTwoSites,OddChargeSite.allowance,
      h0,h1,h2,h3]
  simp only [per,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,
    nsmul_eq_mul]
  have f : (Finset.univ.filter fun i => i∈nativeFiniteOneSites D) = nativeFiniteOneSites D := by ext; simp
  have e : (Finset.univ.filter fun i => i∈nativeExceptionalTwoSites D) = nativeExceptionalTwoSites D := by ext; simp
  rw [f,e]
  unfold KerD45Data.n0 KerD45Data.n1 KerD45Data.n3
  ring

/-- Profile-only version of the native 27-fold estimate. The graph-slack cap
can be the smaller of independently proved upper bounds. -/
theorem native_zero_P0_profile_odd_bound {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (bn : D.gj 1≠0)
    (small : ∀ i, D.k i≤3)
    (primitive : ∀ i, D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (highGate : 7*D.W_F+2097152+8 < 8*(D.n2+D.n3)+23*wY + min (8*D.n3) (D.W_F-5242874))
    (widthGate : D.W_F+1-5*wY+2*(D.n0+D.n1) < 433774)
    (slack : ℕ) (hSlack : D.W_F-wY+1-fitLoad D ≤ slack) :
    27*((denominator (D.gj 2)).natDegree : ℤ) ≤
      2*(9*(D.W_F : ℤ)-25*(wY : ℤ)+5-11*2097152+11*D.n0+10*D.n1-18*D.n3)+
        7*((D.W_F+1-5*wY : ℕ) : ℤ)+10*slack+20*D.n0-4*D.n1+
        16*(nativeFiniteOneSites D).card+16*(nativeExceptionalTwoSites D).card+20*D.n3 := by
  have e := native_zero_P0_global_odd_bound S p0 bn small primitive highGate widthGate
  rw [sum_nativeOddSite_base D small,sum_nativeOddSite_allowance D small] at e
  have a := D.natDegree_gj_le 2
  have r := D.natDegree_ResY_le
  have n := D.n_sum_eq_N
  have lo := D.hWF_lo
  change (D.gj 2).natDegree ≤ D.W_F+1-5242875 at a
  change D.ResY.natDegree ≤ 9*D.W_F-26214375+5 at r
  change D.n0+D.n1+D.n2+D.n3=2097152 at n
  change 5242875 ≤ D.W_F+1 at lo
  simp only [show wY=1048575 from rfl, Nat.cast_ofNat] at e hSlack ⊢
  omega



end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
