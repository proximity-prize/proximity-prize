-- Keep memory-intensive proofs sequential on the verifier.
import ProximityPrize.SubmissionBinaryLower.Binary6407IntSmallCertsPart3
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceSquareBranch6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceRationalContact6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaPoleForms6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceOddDegree6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceNonzeroSquareContacts6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearResultant6407
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNativeBudgets6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceOriginalResultantSum6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralTPoleLocal6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
import ProximityPrize.SubmissionBinaryLower.GradedTailBox6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearLine6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousShearCoordinates6407
import ProximityPrize.SubmissionBinaryLower.GradedShearResultant6407
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleLabels6407

-- Source unit NativePlacePureSquareOrders6407.lean
section UnitOfNativePlacePureSquareOrders6407
set_option Elab.async false

-- merged module NativePlaceBetaNodeRows6407
section Merged_NativePlaceBetaNodeRows6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407TerminalResultant
open B6407ExteriorNative B6407ExteriorHasse B6407HighThreeProfile B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 2800000

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]

def betaContactConstant (k : ℕ) : ℤ := if 2≤k then 3 else if 1≤k then 1 else 0

def betaDerivativeConstant (k : ℕ) : ℕ := if 2≤k then 4 else if 1≤k then 2 else 0

def betaWronskianConstant (k : ℕ) : ℤ := if 2≤k then 5 else if 1≤k then 1 else 0

def betaNodePoleAllowance (k : ℕ) : ℤ := if 2≤k then 0 else if 1≤k then 11 else 13

def betaLevelZeroNodeAllowance (k : ℕ) : ℤ := if 2≤k then 1 else if 1≤k then 2 else 3

def betaUniqueMinimum (u a b c : ℤ) : Prop :=
  (u=a ∧ a<b ∧ a<c) ∨ (u=b ∧ b<a ∧ b<c) ∨ (u=c ∧ c<a ∧ c<b)

/-- Order conditions used in the unforced beta node types. -/
structure BetaNodeOrders (k : ℕ) (a H ρ τ yₙ θ γ m : ℤ) : Prop where
  leading_nonnegative : 0≤a
  middle_lower : -1≤H
  middle_high : 2≤k → 0≤H
  numerator_order : 0≤τ
  source_order : yₙ=(if 0<τ then 1 else 0)
  wronskian_nonnegative : 0≤θ
  wronskian_order : 2*θ=a+H-yₙ+8*τ
  determinant_order : γ=a+2*ρ
  determinant_regular_high : 1≤k → 0≤γ
  determinant_low : -1≤γ
  plane_pole : 0≤m → m≤2*γ+2-betaContactConstant k
  signed_plane_contact : min ((m+betaContactConstant k+1)/2) (θ-m)≤1+γ
  middle_wronskian_contact : 5*m+betaWronskianConstant k≤2*θ
  leading_parity : a-m<0 → (a-m)%2=0
  middle_parity : 1+H-m<0 → (1+H-m)%2=0
  middle_high_odd_contact : 2≤k → (1+H-m)%2=1 → 2≤H-m
  unique_minimum_contact : ∀ u,
    betaUniqueMinimum u (a-4*m) (1+H-2*m) (a+3+yₙ+4*ρ-8*τ) →
      betaContactConstant k≤u ∧ ((u-m)%2=1 → (betaDerivativeConstant k : ℤ)≤u-m-1)
  off_numerator_pole : τ=0 → ρ<0 → 20*(-ρ)≤7*a+betaNodePoleAllowance k

theorem BetaNodeOrders.zero_contact_truncate {a H ρ τ yₙ θ γ m : ℤ}
    (B : BetaNodeOrders 0 a H ρ τ yₙ θ γ m) : BetaNodeOrders 0 a H ρ τ yₙ θ γ (max 0 m) := by
  by_cases hm : 0≤m
  · simpa only [max_eq_right hm] using B
  rw [max_eq_left (by omega : m≤0)]
  have a0 := B.leading_nonnegative
  have h := B.middle_lower
  have g := B.determinant_low
  have th := B.wronskian_nonnegative
  have third : 0 ≤ a+3+yₙ+4*ρ-8*τ := by
    by_contra! neg
    have n := (B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
    norm_num [betaContactConstant] at n
    omega
  refine ⟨a0,h,B.middle_high,B.numerator_order,B.source_order,th,B.wronskian_order,B.determinant_order,
    B.determinant_regular_high,g,?_,?_,?_,?_,?_,?_,?_,B.off_numerator_pole⟩
  · norm_num [betaContactConstant] <;> omega
  · norm_num [betaContactConstant] <;> omega
  · norm_num [betaWronskianConstant] <;> omega
  · omega
  · omega
  · omega
  · intro u hu
    unfold betaUniqueMinimum at hu
    simp [betaContactConstant,betaDerivativeConstant] at hu ⊢
    omega

theorem BetaNodeOrders.zero_contact_root_shape_truncate {a H ρ τ yₙ θ γ m : ℤ}
    (B : BetaNodeOrders 0 a H ρ τ yₙ θ γ m) (positive : 0<τ)
    (shape : BetaNodeRootOrder a H ρ τ m 0) : BetaNodeRootOrder a H ρ τ (max 0 m) 0 := by
  by_cases hm : 0≤m
  · simpa only [max_eq_right hm] using shape
  rw [max_eq_left (by omega : m≤0)]
  have a0 := B.leading_nonnegative
  have H0 := B.middle_lower
  have y := B.source_order
  rw [if_pos positive] at y
  have c : 0≤a+4+4*ρ-8*τ := by
    by_contra! neg
    have t := (B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
    norm_num [betaContactConstant] at t
    omega
  rcases lt_trichotomy (-ρ) (1-2*τ) with lt | eq | gt
  · refine ⟨a,Or.inl ⟨by omega,by omega⟩,Or.inl ⟨a0,by omega⟩⟩
  · refine ⟨a+4+4*ρ-8*τ,Or.inr (Or.inr ⟨by omega,le_rfl,by omega⟩),Or.inl ⟨c,by omega⟩⟩
  · refine ⟨a+4+4*ρ-8*τ,Or.inr (Or.inl ⟨by omega,rfl⟩),Or.inl ⟨c,by omega⟩⟩

theorem BetaNodeOrders.third_term_alternative {k : ℕ} {a H ρ τ yₙ θ γ m : ℤ}
    (B : BetaNodeOrders k a H ρ τ yₙ θ γ m) :
    a-4*m≤a+3+yₙ+4*ρ-8*τ ∨ 1+H-2*m≤a+3+yₙ+4*ρ-8*τ ∨
      betaContactConstant k≤a+3+yₙ+4*ρ-8*τ := by
  by_contra! bad
  have h := (B.unique_minimum_contact _ (Or.inr (Or.inr ⟨rfl,bad.1,bad.2.1⟩))).1
  omega


theorem BetaNodeOrders.high_simple_denominator_root {k : ℕ} {a H ρ yₙ θ γ m : ℤ}
    (B : BetaNodeOrders k a H ρ 1 yₙ θ γ m) (hi : 2≤k) :
    2≤γ ∨ (a=1 ∧ ρ=0 ∧ m=1 ∧ 2≤H ∧ H%2=0) := by
  have a0 := B.leading_nonnegative
  have H0 := B.middle_high hi
  have γ0 := B.determinant_regular_high (by omega)
  have γform := B.determinant_order
  have θform := B.wronskian_order
  have yn : yₙ=1 := by simpa using B.source_order
  let A₃ := a+3+yₙ+4*ρ-8
  have alt : a-4*m≤A₃ ∨ 1+H-2*m≤A₃ ∨ betaContactConstant k≤A₃ := by
    by_contra! fail
    have h := (B.unique_minimum_contact A₃ (Or.inr (Or.inr ⟨rfl,fail.1,fail.2.1⟩))).1
    omega
  have c0 : betaContactConstant k=3 := by simp [betaContactConstant,hi]
  have w0 : betaWronskianConstant k=5 := by simp [betaWronskianConstant,hi]
  have w := B.middle_wronskian_contact
  rw [w0] at w
  by_cases result : 2≤γ
  · exact Or.inl result
  rw [c0] at alt
  dsimp only [A₃] at alt
  have m0 : 0≤m := by omega
  have pol := B.plane_pole m0
  rw [c0] at pol
  exact Or.inr (by omega)

theorem BetaNodeOrders.level_zero_root_charge {k : ℕ} {a H ρ τ yₙ θ γ m : ℤ}
    (B : BetaNodeOrders k a H ρ τ yₙ θ γ m) (positive : 0<τ) :
    2*τ-γ-betaLevelZeroNodeAllowance k≤4*(τ-1) := by
  have low := B.determinant_low
  unfold betaLevelZeroNodeAllowance
  split_ifs with high one
  · have h := B.determinant_regular_high (by omega)
    by_cases t : τ=1
    · subst τ
      rcases B.high_simple_denominator_root high with big|small
      · omega
      · have e := B.determinant_order
        omega
    · omega
  · have h := B.determinant_regular_high one
    omega
  · omega


private theorem determinant_node_bounds (k : ℕ) (a H ρ τ yₙ θ γ m p : ℤ)
    (an : 0≤a) (Hn : -1≤H) (Hhigh : 2≤k → 0≤H) (τn : 0≤τ)
    (yn : yₙ=(if 0<τ then 1 else 0)) (det : γ=a+2*ρ)
    (p_lower : m+betaContactConstant k≤2*p)
    (w_lower : 5*m+betaWronskianConstant k≤2*θ)
    (tri : min (θ-m) p≤1+γ)
    (unique : a+3+yₙ+4*ρ-8*τ<a-4*m → a+3+yₙ+4*ρ-8*τ<1+H-2*m →
      betaContactConstant k≤a+3+yₙ+4*ρ-8*τ) :
    (1≤k → 0≤γ) ∧ -1≤γ ∧ (0≤m → m≤2*γ+2-betaContactConstant k) := by
  have e : betaContactConstant k≤betaWronskianConstant k := by
    simp only [betaContactConstant,betaWronskianConstant]
    split_ifs <;> omega
  have nonneg_m (hm : 0≤m) : m≤2*γ+2-betaContactConstant k := by omega
  have neg_m (hm : m<0) : betaContactConstant k≤a+3+yₙ+4*ρ-8*τ := by
    have cA : betaContactConstant k≤a-4*m := by
      unfold betaContactConstant
      split_ifs <;> omega
    have cB : betaContactConstant k≤1+H-2*m := by
      unfold betaContactConstant
      split_ifs with hi pos
      · have := Hhigh hi
        omega
      · omega
      · omega
    by_contra! low
    have := unique (by omega) (by omega)
    omega
  refine ⟨?_,?_,nonneg_m⟩
  · intro hk
    by_cases hm : 0≤m
    · have h := nonneg_m hm
      unfold betaContactConstant at h
      split_ifs at h <;> omega
    · have h := neg_m (by omega)
      unfold betaContactConstant at h
      split_ifs at h <;> split_ifs at yn <;> omega
  · by_cases hm : 0≤m
    · have h := nonneg_m hm
      unfold betaContactConstant at h
      split_ifs at h <;> omega
    · have h := neg_m (by omega)
      unfold betaContactConstant at h
      split_ifs at h <;> split_ifs at yn <;> omega

/-- Local node orders attached to genuine flat beta data. The raw signed
plane order is retained, including regular matches. -/
theorem native_beta_node_orders_and_root_shape {D : KerD45Data} {S : KerD45Syzygy D}
    {p q r : K[X]} (B : NativeFlatBetaData S p q r) (i : I) (small : D.k i≤4)
    (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    let x := BinaryIRSProfile.domain i
    ∃ liftY : K[X], liftY.derivative=0 ∧ (X-C x)^8∣liftY-C (D.y i) ∧
      planeValue S+planeMap liftY≠0 ∧
      BetaNodeOrders (D.k i) ((D.gj 2).rootMultiplicity x) (ord x (planeMap (D.gj 1)/planeMap Ndom))
        (ord x B.R) (B.d.rootMultiplicity x) (B.source.rootMultiplicity x) (q.rootMultiplicity x)
        (ord x B.rootK) (-ord x (planeValue S+planeMap liftY)) ∧
      (0<B.d.rootMultiplicity x →
        BetaNodeRootOrder ((D.gj 2).rootMultiplicity x) (ord x (planeMap (D.gj 1)/planeMap Ndom))
          (ord x B.R) (B.d.rootMultiplicity x) (-ord x (planeValue S+planeMap liftY)) (betaContactConstant (D.k i))) := by
  dsimp only
  let x := BinaryIRSProfile.domain i
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let M := Ndom
  let k := D.k i
  let δ := S.p.comp (X^2)
  have nz (P : K[X]) (hn : P≠0) : planeMap P≠0 :=
    fun y => hn ((IsFractionRing.injective K[X] E) (by simpa using y))
  have an := D.g2_ne_zero
  have md := locator_structure.1
  have lc := locator_structure.2.1
  have mder : M.derivative≠0 := by rw [md]; exact C_ne_zero.mpr lc
  have mn : M≠0 := fun y => mder (by rw [y,derivative_zero])
  have mOrder : M.rootMultiplicity x=1 := by
    have h := (rootMultiplicity_pos mn).mpr (locator_root i)
    have u := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero M x mder
    rw [md,rootMultiplicity_C] at u
    change 0<M.rootMultiplicity x at h
    omega
  have ordM : ord x (planeMap M)=1 := by rw [ord_algebraMap,mOrder,Nat.cast_one]
  let v := planeValue S
  obtain ⟨liftY,flat,jets,Ve,he,pne,rne⟩ := exists_flat_quartic_lift x (D.y i)
    (planeMap a) (planeMap b) (planeMap c) (planeMap p) (planeMap q) (planeMap r) v (nz _ an) (nz _ qn)
  let V := v+planeMap liftY
  change V≠0 at Ve
  let U := S.R+δ*liftY
  let h := D.f1.eval liftY
  let P := p+q*liftY
  let rr := r+q*liftY^2
  have hf : h=a*liftY^4+b*liftY^2+c := by
    unfold h
    rw [D.f1_eq_sum,Fin.sum_univ_three]
    simp [eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c]
    ring
  have hn : h≠0 := fun y => he (by simpa only [hf,map_add,map_mul,map_pow,map_zero] using congrArg planeMap y)
  have pn : P≠0 := fun y => pne (by simpa only [P,map_add,map_mul,map_zero] using congrArg planeMap y)
  have rn : rr≠0 := fun y => rne (by simpa only [rr,map_add,map_mul,map_pow,map_zero] using congrArg planeMap y)
  have dn : δ≠0 := fun y => S.hp ((comp_X_sq_eq_zero_iff _).mp y)
  have Vq : V=planeMap U/planeMap δ := by
    have := nz _ dn
    unfold V U v planeValue
    simp only [map_add,map_mul]
    change planeMap S.R/planeMap δ+planeMap liftY=_
    field_simp
  have un : U≠0 := fun y => Ve (by change V=0; rw [Vq,y,map_zero,zero_div])
  obtain ⟨cp,cr⟩ := native_mixed_wronskian_contacts S i small p q r liftY flat jets un p2 q2 r2 pn rn
  let m := -ord x V
  let aa := (a.rootMultiplicity x : ℤ)
  let H := ord x (planeMap b/planeMap M)
  let ρ := ord x B.R
  let τ := (B.d.rootMultiplicity x : ℤ)
  let yₙ := (B.source.rootMultiplicity x : ℤ)
  let θ := (q.rootMultiplicity x : ℤ)
  let γ := ord x B.rootK
  have Hform : H=(b.rootMultiplicity x : ℤ)-1 := by
    unfold H
    rw [ord_fraction x bn mn,mOrder,Nat.cast_one]
  have hC := (le_rootMultiplicity_iff hn).mpr (native_horizontal_slope_contact_flat_lift i small liftY jets)
  have hB := (le_rootMultiplicity_iff bn).mpr (native_middle_contact (D := D) i)
  change 2*k-1≤h.rootMultiplicity x at hC
  change 2*k-3≤b.rootMultiplicity x at hB
  have Hhigh : 2≤k → 0≤H := by rw [Hform]; omega
  have c0 : betaContactConstant k≤(h.rootMultiplicity x : ℤ) := by
    unfold betaContactConstant
    split_ifs <;> omega
  have rform : planeMap rr=planeMap q*V^2 := by
    simp only [rr,V,map_add,map_mul,map_pow,add_pow_char _ _ 2]
    rw [B.centre]
    dsimp only [v]
    ring
  have ordR := congrArg (ord x) rform
  rw [ord_algebraMap,ord_mul _ (nz _ qn) (pow_ne_zero 2 Ve),ord_pow _ Ve,ord_algebraMap] at ordR
  have ordR' : (rr.rootMultiplicity x : ℤ)=θ-2*m := by
    rw [ordR]
    dsimp only [θ,m]
    ring
  have pContact : m+betaContactConstant k≤2*(P.rootMultiplicity x : ℤ) := by
    change min (aa+2*(k:ℤ)) ((h.rootMultiplicity x : ℤ)+max 0 (2*(k:ℤ)-4))≤
      2*(P.rootMultiplicity x : ℤ)+ord x V at cp
    dsimp only [m]
    unfold betaContactConstant
    split_ifs <;> omega
  have rContact : 5*m+betaWronskianConstant k≤2*θ := by
    change min ((b.rootMultiplicity x : ℤ)+2*(k:ℤ)) ((h.rootMultiplicity x : ℤ)+max 0 (2*(k:ℤ)-2))≤
      2*(rr.rootMultiplicity x : ℤ)+ord x V at cr
    rw [ordR'] at cr
    dsimp only [m] at cr ⊢
    unfold betaWronskianConstant
    split_ifs <;> omega
  have shiftDet : (planeMap P)^2+planeMap q*planeMap rr=(planeMap M)^2*B.rootK^2 := by
    simp only [P,rr,map_add,map_mul,map_pow,add_pow_char _ _ 2,mul_pow]
    linear_combination B.determinant+CharTwo.two_eq_zero (R := E)*(planeMap q)^2*(planeMap liftY)^2
  have knLine : planeMap q*V+planeMap P=planeMap M*B.rootK := by
    rw [rform] at shiftDet
    have eq : (planeMap q*V+planeMap P)^2=(planeMap M*B.rootK)^2 := by
      rw [add_pow_char _ _ 2,mul_pow,mul_pow]
      linear_combination shiftDet
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun z => z.trans (CharTwo.neg_eq _))
  have tri := (ord_triangle_of_add x (mul_ne_zero (nz _ qn) Ve) (nz _ pn)
    (mul_ne_zero (nz _ mn) B.rootK_ne) knLine).1
  rw [ord_mul _ (nz _ qn) Ve,ord_mul _ (nz _ mn) B.rootK_ne,ordM,ord_algebraMap,ord_algebraMap] at tri
  have tri' : min (θ-m) (P.rootMultiplicity x : ℤ)≤1+γ := by
    dsimp only [θ,m,γ]
    omega
  obtain ⟨gc,gc4,rootForm⟩ := B.rootK_form
  have gcne : gc≠0 := fun z => lc (by rw [← gc4,z,zero_pow (by decide)])
  have gammaEq : γ=aa+2*ρ := by
    unfold γ
    rw [rootForm,ord_mul _ (nz _ an) (pow_ne_zero 2 (mul_ne_zero (nz _ (C_ne_zero.mpr gcne)) B.R_ne)),
      ord_pow _ (mul_ne_zero (nz _ (C_ne_zero.mpr gcne)) B.R_ne),
      ord_mul _ (nz _ (C_ne_zero.mpr gcne)) B.R_ne,ord_algebraMap,ord_algebraMap,rootMultiplicity_C]
    simp only [aa,a,ρ,Nat.cast_zero,Nat.cast_ofNat,zero_add]
  have srcEq : yₙ=(if 0<τ then 1 else 0) := by
    have cl := beta_source_root_classification M B.d B.e B.source (Ndom.coeff 1) lc B.coprime
      B.source_form B.source_derivative x
    by_cases hd : B.d.eval x=0
    · have pos := (rootMultiplicity_pos B.d_ne).mpr hd
      have v := ((cl.1 hd).2.2 (locator_root i))
      have tpos : 0<τ := by
        change (0:ℤ)<(B.d.rootMultiplicity x:ℤ)
        exact_mod_cast pos
      have y₁ : yₙ=1 := by change ((B.source.rootMultiplicity x):ℤ)=1; rw [v,Nat.cast_one]
      rw [y₁,if_pos tpos]
    · have ev : B.source.eval x≠0 := by
        rw [B.source_form,eval_add,eval_mul,eval_pow,eval_pow,locator_root i,zero_mul,zero_add]
        exact pow_ne_zero 8 hd
      have t0 : τ=0 := by change ((B.d.rootMultiplicity x):ℤ)=0; rw [rootMultiplicity_eq_zero hd,Nat.cast_zero]
      have y₀ : yₙ=0 := by change ((B.source.rootMultiplicity x):ℤ)=0; rw [rootMultiplicity_eq_zero ev,Nat.cast_zero]
      rw [y₀,if_neg (by omega)]
  have srcNe : B.source≠0 := by
    intro z
    have d := B.source_derivative
    rw [z,derivative_zero] at d
    exact mul_ne_zero (C_ne_zero.mpr lc) (pow_ne_zero 8 B.e_ne) d.symm
  let f₁ := rationalOdd (nativeBetaCoefficient D)/(planeMap B.e)^4
  have f₁n : f₁≠0 := div_ne_zero B.odd_ne (pow_ne_zero 4 (nz _ B.e_ne))
  have f₁ord := congrArg (ord x) B.wronskian_form
  change ord x (planeMap q)=ord x (f₁*(planeMap B.d)^4) at f₁ord
  rw [ord_mul _ f₁n (pow_ne_zero 4 (nz _ B.d_ne)),ord_pow _ (nz _ B.d_ne),ord_algebraMap,ord_algebraMap] at f₁ord
  have fb : nativeBetaCoefficient D=planeMap a*(planeMap b/planeMap M) := by
    unfold nativeBetaCoefficient a b M
    rw [map_mul,mul_div_assoc]
  have ff := congrArg (ord x) B.coefficient_form
  change ord x (planeMap (C (Ndom.coeff 1))*nativeBetaCoefficient D)=ord x (f₁^2*planeMap B.source) at ff
  rw [fb,ord_mul _ (nz _ (C_ne_zero.mpr lc)) (mul_ne_zero (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn))),
    ord_mul _ (nz _ an) (div_ne_zero (nz _ bn) (nz _ mn)),ord_mul _ (pow_ne_zero 2 f₁n) (nz _ srcNe),
    ord_pow _ f₁n,ord_algebraMap,rootMultiplicity_C,ord_algebraMap,ord_algebraMap] at ff
  have orderSum : 2*θ=aa+H-yₙ+8*τ := by
    norm_num only [Nat.cast_ofNat] at f₁ord ff
    change θ=ord x f₁+4*τ at f₁ord
    change 0+(aa+H)=2*ord x f₁+yₙ at ff
    omega
  let A₁ := planeMap a*V^4
  let A₂ := planeMap b*V^2
  let A₃ := planeMap a*(planeMap M)^3*planeMap B.source*B.R^4/(planeMap B.d)^8
  have A₁n : A₁≠0 := mul_ne_zero (nz _ an) (pow_ne_zero 4 Ve)
  have A₂n : A₂≠0 := mul_ne_zero (nz _ bn) (pow_ne_zero 2 Ve)
  have A₃n : A₃≠0 := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an)
    (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe)) (pow_ne_zero 4 B.R_ne)) (pow_ne_zero 8 (nz _ B.d_ne))
  have sum : planeMap h=A₁+A₂+A₃ := by
    simp only [hf,map_add,map_mul,map_pow]
    rw [B.quartic_value]
    unfold A₁ A₂ A₃
    rw [show V^4=v^4+(planeMap liftY)^4 from add_pow_char_pow v (planeMap liftY) 2 2,
      show V^2=v^2+(planeMap liftY)^2 from add_pow_char v (planeMap liftY) 2]
    dsimp only [a,b,M,v]
    ring
  have aone : ord x A₁=aa-4*m := by
    unfold A₁
    rw [ord_mul _ (nz _ an) (pow_ne_zero 4 Ve),ord_pow _ Ve,ord_algebraMap]
    dsimp only [aa,m]
    ring
  have atwo : ord x A₂=1+H-2*m := by
    unfold A₂
    rw [ord_mul _ (nz _ bn) (pow_ne_zero 2 Ve),ord_pow _ Ve,ord_algebraMap,Hform]
    dsimp only [m]
    ring
  have athree : ord x A₃=aa+3+yₙ+4*ρ-8*τ := by
    unfold A₃
    rw [ord_div _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn)))
      (nz _ srcNe)) (pow_ne_zero 4 B.R_ne)) (pow_ne_zero 8 (nz _ B.d_ne)),
      ord_mul _ (mul_ne_zero (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe))
        (pow_ne_zero 4 B.R_ne), ord_mul _ (mul_ne_zero (nz _ an) (pow_ne_zero 3 (nz _ mn))) (nz _ srcNe),
      ord_mul _ (nz _ an) (pow_ne_zero 3 (nz _ mn)),ord_pow _ (nz _ mn),ord_pow _ B.R_ne,ord_pow _ (nz _ B.d_ne),
      ordM,ord_algebraMap,ord_algebraMap,ord_algebraMap]
    dsimp only [aa,yₙ,ρ,τ]
    ring
  have low (u : ℤ) (low : betaUniqueMinimum u (aa-4*m) (1+H-2*m) (aa+3+yₙ+4*ρ-8*τ)) :
      ord x (planeMap h)=u := by
    rw [← aone,← atwo,← athree] at low
    rcases low with ⟨rfl,e₁,e₂⟩|⟨rfl,e₁,e₂⟩|⟨rfl,e₁,e₂⟩
    · rw [sum,ord_sum_three_unique_least x A₁n A₂n A₃n e₁ e₂]
    · rw [sum,add_comm A₁ A₂,ord_sum_three_unique_least x A₂n A₁n A₃n e₁ e₂]
    · rw [sum,show A₁+A₂+A₃=A₃+A₁+A₂ by ring,ord_sum_three_unique_least x A₃n A₁n A₂n e₁ e₂]
  have deriv (P : K[X]) (Pn : P≠0) (n : ℕ) (divides : (X-C x)^n*δ∣(P*U).derivative)
      (odd : (ord x (planeMap P*V))%2=1) : (n : ℤ)≤ord x (planeMap P*V)-1 := by
    have der := rational_derivative_odd_order x (mul_ne_zero (nz _ Pn) Ve) odd
    have f : planeMap P*V=planeMap (P*U)/planeMap δ := by rw [Vq,map_mul,mul_div_assoc]
    rw [f] at der ⊢
    have cb := rational_derivative_contact_of_dvd x (P*U) δ dn (derivative_comp_square _) n divides
    exact cb.elim (fun z => (der.1 z).elim) (fun le => by rw [der.2] at le; exact le)
  obtain ⟨dc,db,da⟩ := native_derivative_contacts_of_flat_lift S i small liftY flat jets
  have unique (u : ℤ) (least : betaUniqueMinimum u (aa-4*m) (1+H-2*m) (aa+3+yₙ+4*ρ-8*τ)) :
      betaContactConstant k≤u ∧ ((u-m)%2=1 → (betaDerivativeConstant k : ℤ)≤u-m-1) := by
    have mu := low u least
    refine ⟨by rw [ord_algebraMap] at mu; omega,?_⟩
    intro odd
    have prod := ord_mul x (nz _ hn) Ve
    rw [mu] at prod
    have prod' : ord x (planeMap h*V)=u-m := by
      rw [prod]
      dsimp only [m]
      ring
    have nle : betaDerivativeConstant k≤2*k := by unfold betaDerivativeConstant; split_ifs <;> omega
    have cb := deriv h hn (betaDerivativeConstant k) ((mul_dvd_mul_right (pow_dvd_pow _ nle) δ).trans dc)
      (by rw [prod']; exact odd)
    rw [prod'] at cb
    exact cb
  have aVOrder : ord x (planeMap a*V)=aa-m := by
    rw [ord_mul x (nz _ an) Ve,ord_algebraMap]
    dsimp only [aa,m]
    ring
  have bVOrder : ord x (planeMap b*V)=1+H-m := by
    rw [ord_mul x (nz _ bn) Ve,ord_algebraMap,Hform]
    dsimp only [m]
    ring
  have ap : aa-m<0 → (aa-m)%2=0 := by
    intro lt
    by_contra! contra
    have odd : (aa-m)%2=1 := by omega
    have h := deriv a an (2*k-4) da (by rw [aVOrder]; exact odd)
    rw [aVOrder] at h
    omega
  have bp : 1+H-m<0 → (1+H-m)%2=0 := by
    intro lt
    by_contra! contra
    have odd : (1+H-m)%2=1 := by omega
    have h := deriv b bn (2*k-2) db (by rw [bVOrder]; exact odd)
    rw [bVOrder] at h
    omega
  have bh : 2≤k → (1+H-m)%2=1 → 2≤H-m := by
    intro hi odd
    have h := deriv b bn (2*k-2) db (by rw [bVOrder]; exact odd)
    rw [bVOrder] at h
    omega
  have aaNon : 0≤aa := Int.natCast_nonneg _
  have τNon : 0≤τ := Int.natCast_nonneg _
  have θNon : 0≤θ := Int.natCast_nonneg _
  have hlo : -1≤H := by rw [Hform]; omega
  have bounds := determinant_node_bounds k aa H ρ τ yₙ θ γ m (P.rootMultiplicity x)
    aaNon hlo Hhigh τNon srcEq gammaEq pContact rContact tri'
    (fun h₁ h₂ => (unique _ (Or.inr (Or.inr ⟨rfl,h₁,h₂⟩))).1)
  have signed : min ((m+betaContactConstant k+1)/2) (θ-m)≤1+γ := by omega
  have source : planeMap B.source=planeMap M*(planeMap B.e)^8+(planeMap B.d)^8 := by
    simpa only [M,map_add,map_mul,map_pow] using congrArg planeMap B.source_form
  have full : planeMap h=planeMap a*V^4+planeMap b*V^2+
      planeMap a*(planeMap M)^3*(planeMap M*(planeMap B.e)^8+(planeMap B.d)^8)*B.R^4/(planeMap B.d)^8 := by
    simpa only [A₁,A₂,A₃,source] using sum
  have co : betaContactConstant k≤ord x (planeMap h) := by rw [ord_algebraMap]; exact c0
  have offRoot (order0 : τ=0) (pole : ρ<0) : 20*(-ρ)≤7*aa+betaNodePoleAllowance k := by
    have yo : yₙ=0 := by simp [srcEq,order0]
    have wr : 5*(-ord x V)+betaWronskianConstant k≤ord x (planeMap a)+ord x (planeMap b)-1 := by
      rw [ord_algebraMap,ord_algebraMap]
      change 5*m+betaWronskianConstant k≤aa+(b.rootMultiplicity x : ℤ)-1
      omega
    have both := beta_original_off_numerator_pole x (planeMap a) (planeMap b) (planeMap h) V
      (planeMap M) (planeMap B.d) (planeMap B.e) B.R (betaContactConstant k) (betaWronskianConstant k)
      (nz _ an) (nz _ bn) Ve (nz _ mn) (nz _ B.d_ne) B.R_ne ordM co full wr
    rw [ord_algebraMap,ord_algebraMap] at both
    change 4*(-ρ)+betaContactConstant k-3≤aa ∨
      20*(-ρ)≤7*aa-3*((b.rootMultiplicity x : ℤ)-1)+10-2*betaWronskianConstant k at both
    rw [← Hform] at both
    unfold betaContactConstant betaWronskianConstant at both
    unfold betaNodePoleAllowance
    split_ifs at both ⊢ with high one
    · have := Hhigh high
      omega
    · omega
    · omega
  have rootShape (positive : 0<B.d.rootMultiplicity x) : BetaNodeRootOrder aa H ρ τ m (betaContactConstant k) := by
    have root := (rootMultiplicity_pos B.d_ne).mp positive
    have cl := beta_source_root_classification M B.d B.e B.source (Ndom.coeff 1) lc B.coprime
      B.source_form B.source_derivative x
    have eUnit : ord x (planeMap B.e)=0 := by
      rw [ord_algebraMap,rootMultiplicity_eq_zero (cl.1 root).1,Nat.cast_zero]
    have dPos : 0<ord x (planeMap B.d) := by rw [ord_algebraMap]; exact_mod_cast positive
    have e := beta_original_numerator_root x (planeMap a) (planeMap b) (planeMap h) V (planeMap M)
      (planeMap B.d) (planeMap B.e) B.R (betaContactConstant k) (nz _ an) (nz _ bn) Ve (nz _ mn)
      (nz _ B.d_ne) (nz _ B.e_ne) B.R_ne ordM eUnit dPos co full
    rw [ord_algebraMap,ord_algebraMap,ord_algebraMap,←Hform] at e
    exact e
  exact ⟨liftY,flat,jets,Ve,⟨aaNon,hlo,Hhigh,τNon,
    srcEq,θNon,orderSum,gammaEq,bounds.1,bounds.2.1,bounds.2.2,signed,rContact,ap,bp,bh,unique,offRoot⟩,rootShape⟩

theorem native_beta_node_orders {D : KerD45Data} {S : KerD45Syzygy D}
    {p q r : K[X]} (B : NativeFlatBetaData S p q r) (i : I) (small : D.k i≤4)
    (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    let x := BinaryIRSProfile.domain i
    ∃ liftY : K[X], liftY.derivative=0 ∧ (X-C x)^8∣liftY-C (D.y i) ∧
      planeValue S+planeMap liftY≠0 ∧
      BetaNodeOrders (D.k i) ((D.gj 2).rootMultiplicity x) (ord x (planeMap (D.gj 1)/planeMap Ndom))
        (ord x B.R) (B.d.rootMultiplicity x) (B.source.rootMultiplicity x) (q.rootMultiplicity x)
        (ord x B.rootK) (-ord x (planeValue S+planeMap liftY)) := by
  obtain ⟨liftY,flat,jets,non,row,_⟩ := native_beta_node_orders_and_root_shape B i small bn qn p2 q2 r2
  exact ⟨liftY,flat,jets,non,row⟩


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceBetaNodeRows6407

-- merged module NativePlacePureSquareOrders6407
section Merged_NativePlacePureSquareOrders6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial
set_option autoImplicit false
set_option maxRecDepth 4400
set_option maxHeartbeats 1800000

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]

local notation "E" => FractionRing F[X]

private theorem third_low_requires_first_or_middle (x : F) (A B C u : E)
    (an : A≠0) (bn : B≠0) (cn : C≠0) (form : u=A+B+C) (low : ord x C<ord x u) :
    ord x B≤ord x C ∨ ord x A=ord x C := by
  by_cases h : ord x B≤ord x C
  · exact Or.inl h
  right
  by_contra! ne
  rcases lt_or_gt_of_ne ne with h₁|h₁
  · have e := ord_sum_three_unique_least x an bn cn (by omega) h₁
    rw [←form] at e
    omega
  · have e := ord_sum_three_unique_least x cn an bn h₁ (by omega)
    rw [show C+A+B=A+B+C by ring,←form] at e
    omega

/-- At all exterior places, the pure fourth-power quartic forces the
three-times-leading charge. At poles the locator derivative bounds the
possible cancellation of the first and last terms. -/
theorem pure_square_exterior_order (x : F) (a b c v M R lam : E) (γ θ : ℤ)
    (an : a≠0) (bn : b≠0) (mn : M≠0) (rn : R≠0) (ln : lam≠0)
    (mu : ord x M=0) (lu : ord x lam=0) (md : rationalDerivative M=lam)
    (nonnegA : 0≤ord x a) (nonnegB : 0≤ord x b) (nonnegC : 0≤ord x c) (gn : 0≤γ)
    (gForm : γ=ord x a+2*ord x R) (qOrder : 2*θ=ord x a+ord x b)
    (poleContact : v≠0 → 5*(-ord x v)≤2*θ)
    (form : c=a*v^4+b*v^2+a*M^3*R^4) : 3*ord x a≤10*γ := by
  let P := a*M^3*R^4
  have pn : P≠0 := mul_ne_zero (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn)
  have po : ord x P=2*γ-ord x a := by
    unfold P
    rw [ord_mul _ (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn),
      ord_mul _ an (pow_ne_zero 3 mn),ord_pow _ mn,ord_pow _ rn,mu]
    omega
  by_cases aSmall : ord x a≤2*γ
  · omega
  have low : ord x P<ord x c := by rw [po]; omega
  have vn : v≠0 := by
    intro z
    have e : c=P := by rw [form,z]; simp [P]
    rw [e] at low
    omega
  let A := a*v^4
  let B := b*v^2
  have Aord : ord x A=ord x a+4*ord x v := by
    unfold A
    rw [ord_mul _ an (pow_ne_zero 4 vn),ord_pow _ vn]
    ring
  have Bord : ord x B=ord x b+2*ord x v := by
    unfold B
    rw [ord_mul _ bn (pow_ne_zero 2 vn),ord_pow _ vn]
    ring
  have pcon := poleContact vn
  rcases third_low_requires_first_or_middle x A B P c (mul_ne_zero an (pow_ne_zero 4 vn))
    (mul_ne_zero bn (pow_ne_zero 2 vn)) pn form low with h|h
  · rw [Bord,po] at h
    omega
  rw [Aord,po] at h
  by_cases mSmall : -ord x v≤γ
  · omega
  have vr : ord x R=ord x v := by omega
  let Xi := (v/R)^4+M^3
  obtain ⟨zn,zo⟩ := exterior_tail_order x (v/R) M lam mn ln mu lu md
  change Xi≠0 at zn
  change ord x Xi≤1 at zo
  have expr : c=a*R^4*Xi+B := by
    rw [form]
    unfold Xi B
    field_simp
    ring
  have aa : ord x (a*R^4*Xi)=ord x a+4*ord x R+ord x Xi := by
    rw [ord_mul _ (mul_ne_zero an (pow_ne_zero 4 rn)) zn,ord_mul _ an (pow_ne_zero 4 rn),ord_pow _ rn]
    ring
  have lt : ord x (a*R^4*Xi)<ord x B := by rw [aa,Bord]; omega
  have ee := (ord_add_of_lt x (mul_ne_zero (mul_ne_zero an (pow_ne_zero 4 rn)) zn)
    (mul_ne_zero bn (pow_ne_zero 2 vn)) lt).2
  rw [←expr,aa] at ee
  omega

def pureSquareSiteAllowance (k : ℕ) : ℤ := if 2≤k then 0 else if 1≤k then 9 else 13

private theorem pure_square_node_arithmetic (k : ℕ) (a H ρ γ θ m : ℤ)
    (an : 0≤a) (Hn : -1≤H) (Hhi : 2≤k→0≤H) (γlow : -1≤γ) (γhi : 1≤k→0≤γ)
    (gForm : γ=a+2*ρ) (qOrder : 2*θ=a+H)
    (wr : 5*m+betaWronskianConstant k≤2*θ) (unit : H = -1 → 0≤m → m%2=0)
    (third : 3+2*γ-a<betaContactConstant k → 1+H-2*m≤3+2*γ-a) :
    3*a≤10*γ+pureSquareSiteAllowance k := by
  by_cases hi : 2≤k
  · have h0 := Hhi hi
    have g0 := γhi (by omega)
    simp only [betaContactConstant,betaWronskianConstant,pureSquareSiteAllowance,if_pos hi] at wr third ⊢
    by_cases hc : a≤2*γ
    · omega
    have mid := third (by omega)
    by_cases hm : 0≤m <;> omega
  by_cases lo : 1≤k
  · have g0 := γhi lo
    simp only [betaContactConstant,betaWronskianConstant,pureSquareSiteAllowance,if_neg hi,if_pos lo] at wr third ⊢
    by_cases hc : a≤2*γ+2
    · omega
    have mid := third (by omega)
    have m0 : 0≤m := by omega
    by_cases hu : H = -1
    · have hp := unit hu m0
      omega
    · omega
  simp only [betaContactConstant,betaWronskianConstant,pureSquareSiteAllowance,if_neg hi,if_neg lo] at wr third ⊢
  by_cases hc : a≤2*γ+3
  · omega
  have mid := third (by omega)
  omega

/-- At an original point the first and last summands have distinct orders
modulo four. This forces the middle-order bound whenever the last summand
would violate its native contact. -/
theorem pure_square_original_order (x : F) (k : ℕ) (a b c V M R : E) (γ θ : ℤ)
    (an : a≠0) (bn : b≠0) (vn : V≠0) (mn : M≠0) (rn : R≠0)
    (mu : ord x M=1) (nonnegA : 0≤ord x a) (nonnegB : 0≤ord x b)
    (highB : 2≤k→1≤ord x b) (γlow : -1≤γ) (γhi : 1≤k→0≤γ)
    (gForm : γ=ord x a+2*ord x R) (qOrder : 2*θ=ord x a+ord x b-1)
    (contact : betaContactConstant k≤ord x c)
    (wr : 5*(-ord x V)+betaWronskianConstant k≤2*θ)
    (unit : ord x b=0 → 0≤-ord x V → (-ord x V)%2=0)
    (form : c=a*V^4+b*V^2+a*M^3*R^4) : 3*ord x a≤10*γ+pureSquareSiteAllowance k := by
  let A := a*V^4
  let B := b*V^2
  let C := a*M^3*R^4
  have Aord : ord x A=ord x a+4*ord x V := by
    unfold A
    rw [ord_mul _ an (pow_ne_zero 4 vn),ord_pow _ vn]
    ring
  have Bord : ord x B=ord x b+2*ord x V := by
    unfold B
    rw [ord_mul _ bn (pow_ne_zero 2 vn),ord_pow _ vn]
    ring
  have Cord : ord x C=3+2*γ-ord x a := by
    unfold C
    rw [ord_mul _ (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn),
      ord_mul _ an (pow_ne_zero 3 mn),ord_pow _ mn,ord_pow _ rn,mu]
    omega
  have third (h : 3+2*γ-ord x a<betaContactConstant k) :
      1+(ord x b-1)-2*(-ord x V)≤3+2*γ-ord x a := by
    have low : ord x C<ord x c := by rw [Cord]; omega
    rcases third_low_requires_first_or_middle x A B C c (mul_ne_zero an (pow_ne_zero 4 vn))
      (mul_ne_zero bn (pow_ne_zero 2 vn))
      (mul_ne_zero (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 rn)) form low with e|e
    · rw [Bord,Cord] at e
      omega
    · rw [Aord,Cord] at e
      omega
  exact pure_square_node_arithmetic k (ord x a) (ord x b-1) (ord x R) γ θ (-ord x V)
    nonnegA (by omega) (fun h => by have := highB h; omega) γlow γhi gForm (by omega)
    wr (fun h => unit (by omega)) third


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlacePureSquareOrders6407
end UnitOfNativePlacePureSquareOrders6407

-- Source unit NativePlacePureSquareFinite6407.lean
section UnitOfNativePlacePureSquareFinite6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data
open B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse B6407HighThreeProfile B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2500000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "Lx" => FractionRing L[X]
local notation "J" => (algebraMap L[X] Lx)
local notation "jK" => (algebraMap K L)
local notation (priority := high) "X" => Polynomial.X

private theorem locator_not_zero : Ndom≠0 := fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega

private theorem locator_order_one (i : I) : Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1 := by
  obtain ⟨line,mu,_⟩ := locator_structure
  have dn : Ndom.derivative≠0 := by rw [line]; exact C_ne_zero.mpr mu
  have d := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom (BinaryIRSProfile.domain i) dn
  rw [line,rootMultiplicity_C] at d
  have p := (rootMultiplicity_pos locator_not_zero).mpr (locator_root i)
  omega

private theorem field_map_nonzero (f : K[X]) (hn : f≠0) : planeMap f≠0 := fun z =>
  hn ((IsFractionRing.injective K[X] E) (by simpa using z))

private theorem native_pure_square_original_charge {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (data : NativePureSquareData S p q r) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) (i : I) (small : D.k i≤3)
    (primitive : D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let x := BinaryIRSProfile.domain i
    3*((D.gj 2).rootMultiplicity x : ℤ) ≤
      10*ord x data.rootK+pureSquareSiteAllowance (D.k i)-(if D.k i=3 then 27 else 0) := by
  dsimp only
  let x := BinaryIRSProfile.domain i
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let v := planeValue S
  let γ := ord x data.rootK
  let ρ := ord x data.R
  let α := (a.rootMultiplicity x : ℤ)
  have an : a≠0 := D.g2_ne_zero
  have mn := field_map_nonzero _ locator_not_zero
  have lamn := field_map_nonzero _ (C_ne_zero.mpr locator_structure.2.1)
  have M1 : ord x (planeMap Ndom)=1 := by rw [ord_algebraMap,locator_order_one i,Nat.cast_one]
  obtain ⟨g,g4,kForm⟩ := data.root_form
  have gn : g≠0 := fun z => locator_structure.2.1 (by rw [←g4,z,zero_pow (by decide)])
  have gain := field_map_nonzero _ (C_ne_zero.mpr gn)
  have gamma : γ=α+2*ρ := by
    unfold γ
    rw [kForm,ord_mul _ (field_map_nonzero _ an) (pow_ne_zero 2 (mul_ne_zero gain data.R_ne)),
      ord_pow _ (mul_ne_zero gain data.R_ne),ord_mul _ gain data.R_ne,ord_algebraMap,ord_algebraMap,
      rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
  have res := congrArg (ord x) data.resultant_eq
  rw [ord_mul _ (mul_ne_zero (field_map_nonzero _ D.ResY_ne_zero) (field_map_nonzero _ an)) lamn,
    ord_mul _ (field_map_nonzero _ D.ResY_ne_zero) (field_map_nonzero _ an),ord_mul _
    (pow_ne_zero 11 mn) (pow_ne_zero 10 data.rootK_ne),ord_pow _ mn,ord_pow _ data.rootK_ne,M1,
    ord_algebraMap,ord_algebraMap,ord_algebraMap,rootMultiplicity_C] at res
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,add_zero,mul_one] at res
  change (D.ResY.rootMultiplicity x : ℤ)+α=11+10*γ at res
  have resLow := (le_rootMultiplicity_iff D.ResY_ne_zero).mpr (D.pow_dvd_ResY_U0 i)
  change resOrdU0 (D.k i)≤D.ResY.rootMultiplicity x at resLow
  have gammaLow : -1≤γ := by unfold α at res; omega
  have gammaHigh (hi : 1≤D.k i) : 0≤γ := by
    unfold resOrdU0 at resLow
    split_ifs at resLow <;> (dsimp only [α] at res gamma; omega)
  by_cases three : D.k i=3
  · have a1 := (order_three_fibre i three primitive).2.2.2
    change a.rootMultiplicity x=1 at a1
    have a' : α=1 := by unfold α; rw [a1,Nat.cast_one]
    rw [three] at resLow
    change 29≤D.ResY.rootMultiplicity x at resLow
    change 3*α≤10*γ+pureSquareSiteAllowance (D.k i)-(if D.k i=3 then 27 else 0)
    rw [three]
    norm_num [pureSquareSiteAllowance]
    omega
  suffices h : 3*α≤10*γ+pureSquareSiteAllowance (D.k i) by
    simpa only [if_neg three,sub_zero] using h
  obtain ⟨liftY,flat,jets,Vn,Cn,Pn,Rn⟩ := exists_flat_quartic_lift x (D.y i)
    (planeMap a) (planeMap b) (planeMap c) (planeMap p) (planeMap q) (planeMap r) v
    (field_map_nonzero _ an) (field_map_nonzero _ qn)
  let V := v+planeMap liftY
  change V≠0 at Vn
  let δ := S.p.comp (X^2)
  let U := S.R+δ*liftY
  let h := D.f1.eval liftY
  let P := p+q*liftY
  let R := r+q*liftY^2
  have dh : h=a*liftY^4+b*liftY^2+c := by
    unfold h
    rw [D.f1_eq_sum,Fin.sum_univ_three]
    simp [eval_add,eval_mul,eval_pow,eval_X,eval_C,a,b,c]
    ring
  have hn : h≠0 := fun z => Cn (by simpa only [dh,map_add,map_mul,map_pow,map_zero] using congrArg planeMap z)
  have pn : P≠0 := fun z => Pn (by simpa only [P,map_add,map_mul,map_zero] using congrArg planeMap z)
  have rn : R≠0 := fun z => Rn (by simpa only [R,map_add,map_mul,map_pow,map_zero] using congrArg planeMap z)
  have δn : δ≠0 := fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)
  have Vq : V=planeMap U/planeMap δ := by
    have := field_map_nonzero _ δn
    unfold V U v planeValue
    simp only [map_add,map_mul]
    change planeMap S.R/planeMap δ+planeMap liftY=_
    field_simp
  have un : U≠0 := fun z => Vn (by rw [Vq,z,map_zero,zero_div])
  have sm : D.k i≤4 := by omega
  obtain ⟨_,cr⟩ := native_mixed_wronskian_contacts S i sm p q r liftY flat jets un p2 q2 r2 pn rn
  have rForm : planeMap R=planeMap q*V^2 := by
    simp only [R,V,map_add,map_mul,map_pow,add_pow_char _ _ 2]
    rw [data.centre]
    dsimp only [v]
    ring
  have rOrd := congrArg (ord x) rForm
  rw [ord_algebraMap,ord_mul _ (field_map_nonzero _ qn) (pow_ne_zero 2 Vn),ord_pow _ Vn,ord_algebraMap] at rOrd
  have hC := (le_rootMultiplicity_iff hn).mpr (native_horizontal_slope_contact_flat_lift i sm liftY jets)
  have hB := (le_rootMultiplicity_iff bn).mpr (native_middle_contact (D := D) i)
  change 2*D.k i-1≤h.rootMultiplicity x at hC
  change 2*D.k i-3≤b.rootMultiplicity x at hB
  have wr : 5*(-ord x V)+betaWronskianConstant (D.k i)≤2*(q.rootMultiplicity x : ℤ) := by
    change min ((b.rootMultiplicity x : ℤ)+2*(D.k i:ℤ))
      ((h.rootMultiplicity x : ℤ)+max 0 (2*(D.k i:ℤ)-2))≤2*(R.rootMultiplicity x : ℤ)+ord x V at cr
    rw [rOrd] at cr
    unfold betaWronskianConstant
    split_ifs <;> omega
  have c0 : betaContactConstant (D.k i)≤ord x (planeMap h) := by
    rw [ord_algebraMap]
    unfold betaContactConstant
    split_ifs <;> omega
  have qF := data.q_form
  unfold nativeBetaCoefficient at qF
  rw [map_mul] at qF
  have qO := congrArg (ord x) qF
  have lam0 : ord x (planeMap (C (Ndom.coeff 1)))=0 := by
    rw [ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
  rw [ord_pow _ (field_map_nonzero _ qn),ord_mul _ lamn
    (div_ne_zero (mul_ne_zero (field_map_nonzero _ an) (field_map_nonzero _ bn)) mn),
    ord_div _ (mul_ne_zero (field_map_nonzero _ an) (field_map_nonzero _ bn)) mn,
    ord_mul _ (field_map_nonzero _ an) (field_map_nonzero _ bn),M1,ord_algebraMap,lam0] at qO
  norm_num only [Nat.cast_zero,Nat.cast_ofNat,zero_add] at qO
  have qo : 2*(q.rootMultiplicity x : ℤ)=ord x (planeMap a)+ord x (planeMap b)-1 := by
    exact qO
  have unit (b0 : ord x (planeMap b)=0) (m0 : 0≤-ord x V) : (-ord x V)%2=0 := by
    by_contra! neq
    have odd : (ord x V)%2=1 := by omega
    have vo : ord x (planeMap b*V)=ord x V := by
      rw [ord_mul _ (field_map_nonzero _ bn) Vn,b0,zero_add]
    have e := rational_derivative_odd_order x (mul_ne_zero (field_map_nonzero _ bn) Vn) (by rw [vo]; exact odd)
    have vF : planeMap b*V=planeMap (b*U)/planeMap δ := by rw [Vq,map_mul,mul_div_assoc]
    rw [vo,vF] at e
    have dvd := (native_derivative_contacts_of_flat_lift S i sm liftY flat jets).2.1
    have d0 : (X-C x)^0*δ∣(b*U).derivative :=
      (mul_dvd_mul_right (pow_dvd_pow _ (Nat.zero_le _)) δ).trans dvd
    have reg := rational_derivative_contact_of_dvd x (b*U) δ δn (derivative_comp_square _) 0 d0
    have low : 1≤ord x V := reg.elim (fun z => (e.1 z).elim) (fun h => by rw [e.2] at h; omega)
    omega
  have form : planeMap h=planeMap a*V^4+planeMap b*V^2+planeMap a*(planeMap Ndom)^3*data.R^4 := by
    rw [dh,map_add,map_add,map_mul,map_mul,map_pow,map_pow,data.quartic]
    rw [show V^4=v^4+(planeMap liftY)^4 from add_pow_char_pow v (planeMap liftY) 2 2,
      show V^2=v^2+(planeMap liftY)^2 from add_pow_char v (planeMap liftY) 2]
    dsimp only [a,b,v]
    ring
  have e := pure_square_original_order x (D.k i) (planeMap a) (planeMap b) (planeMap h) V (planeMap Ndom)
    data.R γ (q.rootMultiplicity x) (field_map_nonzero _ an) (field_map_nonzero _ bn) Vn mn data.R_ne M1
    (by rw [ord_algebraMap]; omega) (by rw [ord_algebraMap]; omega)
    (fun hi => by rw [ord_algebraMap]; omega) gammaLow gammaHigh (by rw [ord_algebraMap]; exact gamma)
    qo c0 wr unit form
  rw [ord_algebraMap] at e
  exact e

private theorem pure_square_allowance_sum (D : KerD45Data) (small : ∀ i, D.k i≤3) :
    (∑ i : I, (pureSquareSiteAllowance (D.k i)-(if D.k i=3 then 27 else 0)))=
      9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3 := by
  have spec (i : I) : pureSquareSiteAllowance (D.k i)-(if D.k i=3 then 27 else 0)=
      (if D.k i=0 then (13:ℤ) else 0)+(if D.k i=1 then 9 else 0)-(if 3≤D.k i then 27 else 0) := by
    unfold pureSquareSiteAllowance
    have s := small i
    split_ifs <;> omega
  simp only [spec,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,
    add_zero,Finset.sum_const,nsmul_eq_mul,Nat.cast_add]
  unfold n0 n1 n3
  ring

private theorem native_pure_square_exterior_charge {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (data : NativePureSquareData S p q r) (bn : D.gj 1≠0) (qn : q≠0)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) (x : L)
    (outside : ∀ i : I,jK (BinaryIRSProfile.domain i)≠x) :
    3*(((D.gj 2).map jK).rootMultiplicity x : ℤ)≤10*ord x (extend jK data.rootK) := by
  let A := (D.gj 2).map jK
  let B := (D.gj 1).map jK
  let C₀ := (D.gj 0).map jK
  let Q := q.map jK
  let R₀ := r.map jK
  let M := Ndom.map jK
  let v := extend jK (planeValue S)
  let R := extend jK data.R
  let γ := ord x (extend jK data.rootK)
  let lam := J (C (jK (Ndom.coeff 1)))
  have un (f : L[X]) (hn : f≠0) : J f≠0 := fun z => hn
    ((IsFractionRing.injective L[X] Lx) (by simpa using z))
  have mn (f : K[X]) (hn : f≠0) : f.map jK≠0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr hn
  have an : J A≠0 := un _ (mn _ D.g2_ne_zero)
  have bn' : J B≠0 := un _ (mn _ bn)
  have qn' : J Q≠0 := un _ (mn _ qn)
  have Mn : J M≠0 := un _ (mn _ locator_not_zero)
  have Rn : R≠0 := (_root_.map_ne_zero (extend jK)).mpr data.R_ne
  have unit := map_locator_at x outside
  have mo : M.rootMultiplicity x=0 := rootMultiplicity_eq_zero unit
  have mu : ord x (J M)=0 := by rw [ord_algebraMap,mo,Nat.cast_zero]
  have ln : lam≠0 := un _ (C_ne_zero.mpr ((_root_.map_ne_zero jK).mpr locator_structure.2.1))
  have lu : ord x lam=0 := by unfold lam; rw [ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
  have md : rationalDerivative (J M)=lam := by
    unfold M lam
    rw [rationalDerivative_algebraMap,derivative_map,locator_structure.1,Polynomial.map_C]
  have re := data.resultant_orders x
  change (((D.ResY.map jK).rootMultiplicity x):ℤ)+A.rootMultiplicity x=11*(M.rootMultiplicity x:ℤ)+10*γ at re
  rw [mo] at re
  have g0 : 0≤γ := by omega
  obtain ⟨g,g4,kform⟩ := data.root_form
  have gn : g≠0 := fun z => locator_structure.2.1 (by rw [←g4,z,zero_pow (by decide)])
  have gne : J (C (jK g))≠0 := un _ (C_ne_zero.mpr ((_root_.map_ne_zero jK).mpr gn))
  have kMap : extend jK data.rootK=J A*(J (C (jK g))*R)^2 := by
    simpa only [A,R,map_mul,map_pow,extend_algebraMap,Polynomial.map_C] using congrArg (extend jK) kform
  have gForm : γ=ord x (J A)+2*ord x R := by
    unfold γ
    have v0 : ord x (J (C (jK g)))=0 := by rw [ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
    rw [kMap,ord_mul _ an (pow_ne_zero 2 (mul_ne_zero gne Rn)),ord_pow _ (mul_ne_zero gne Rn),
      ord_mul _ gne Rn,v0,zero_add,Nat.cast_ofNat]
  have qForm : (J Q)^2=lam*(J A*J B/J M) := by
    simpa only [nativeBetaCoefficient,A,B,M,Q,lam,map_mul,map_pow,map_div₀,extend_algebraMap,
      Polynomial.map_C,Polynomial.map_mul] using congrArg (extend jK) data.q_form
  have ee := congrArg (ord x) qForm
  rw [ord_pow _ qn',ord_mul _ ln (div_ne_zero (mul_ne_zero an bn') Mn),
    ord_div _ (mul_ne_zero an bn') Mn,ord_mul _ an bn',mu,lu,zero_add,sub_zero] at ee
  have qOrder : 2*(Q.rootMultiplicity x : ℤ)=ord x (J A)+ord x (J B) := by
    simpa only [ord_algebraMap,Nat.cast_ofNat] using ee
  have centre : J R₀=J Q*v^2 := by
    simpa only [R₀,Q,v,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.centre
  have rr := native_plane_wronskian_product S 1 0
  rw [←r2,map_pow] at rr
  have rr' : (J R₀)^2*v=J (((D.gj 1)*((D.Pj 0).comp (X^2))+(D.gj 0)*((D.Pj 1).comp (X^2))).map jK) := by
    simpa only [R₀,v,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) rr
  have cForm : J C₀=J A*v^4+J B*v^2+J A*(J M)^3*R^4 := by
    simpa only [A,B,C₀,v,M,R,map_add,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.quartic
  have poleContact (vn : v≠0) : 5*(-ord x v)≤2*(Q.rootMultiplicity x : ℤ) := by
    have R₀n : J R₀≠0 := centre ▸ mul_ne_zero qn' (pow_ne_zero 2 vn)
    have er := congrArg (ord x) rr'
    rw [ord_mul _ (pow_ne_zero 2 R₀n) vn,ord_pow _ R₀n,centre,
      ord_mul _ qn' (pow_ne_zero 2 vn),ord_pow _ vn,ord_algebraMap,ord_algebraMap] at er
    omega
  have e := pure_square_exterior_order x (J A) (J B) (J C₀) v (J M) R lam γ
    (Q.rootMultiplicity x) an bn' Mn Rn ln mu lu md
    (by rw [ord_algebraMap]; omega) (by rw [ord_algebraMap]; omega) (by rw [ord_algebraMap]; omega)
    g0 gForm qOrder poleContact cForm
  rw [ord_algebraMap] at e
  exact e

/-- Genuine pure-square finite-place estimate. It charges order-one and
order-zero sites separately and saves 27 at every primitive order-three
site. All degrees are the signed degrees of the actual native functions. -/
theorem NativePureSquareData.finite_degree_bound {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (data : NativePureSquareData S p q r) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) (small : ∀ i, D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    3*((D.gj 2).natDegree : ℤ)≤10*spatialDegree data.rootK+
      9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3 := by
  let A := (D.gj 2).map jK
  let K₀ := extend jK data.rootK
  let dom := (Finset.univ : Finset I).map nativeDomainEmbedding
  let support := A.roots.toFinset∪((ratModel K₀).num.roots.toFinset∪(ratModel K₀).denom.roots.toFinset)
  let all := dom∪support
  let extra := all\dom
  let cost (x : L) := 3*(A.rootMultiplicity x:ℤ)-10*ord x K₀
  have original (i : I) : cost (nativeDomainEmbedding i)≤
      pureSquareSiteAllowance (D.k i)-(if D.k i=3 then 27 else 0) := by
    have e := native_pure_square_original_charge data bn qn p2 q2 r2 i (small i) (primitive i)
    change 3*((A.rootMultiplicity (jK (BinaryIRSProfile.domain i))):ℤ)-10*
      ord (jK (BinaryIRSProfile.domain i)) (extend jK data.rootK)≤_
    unfold A
    rw [←eq_rootMultiplicity_map (jK).injective,ord_extend jK _ _ data.rootK_ne]
    dsimp only at e
    omega
  have sumOrig : (∑ x∈dom,cost x)≤9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3 := by
    unfold dom
    rw [Finset.sum_map,←pure_square_allowance_sum D small]
    exact Finset.sum_le_sum (fun i _ => original i)
  have sumExtra : (∑ x∈extra,cost x)≤0 := by
    apply Finset.sum_nonpos
    intro x hx
    have h (i : I) : jK (BinaryIRSProfile.domain i)≠x := fun he =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
    have ec := native_pure_square_exterior_charge data bn qn r2 x h
    change 3*(A.rootMultiplicity x:ℤ)≤10*ord x K₀ at ec
    dsimp only [cost]
    omega
  have cover : dom⊆all := Finset.subset_union_left
  have part : all=dom∪extra := (Finset.union_sdiff_of_subset cover).symm
  have dis : Disjoint dom extra := Finset.disjoint_sdiff
  have spent : (∑ x∈all,cost x)≤9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3 := by
    rw [part,Finset.sum_union dis]
    omega
  have aDeg := sum_multiplicities_eq_degree A all
    (Finset.subset_union_left.trans (Finset.subset_union_right : support⊆all))
  have Kdeg := sum_ord_eq_intDegree K₀ all
    (Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right : support⊆all)))
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right : support⊆all)))
  change (∑ x∈all,ord x K₀)=spatialDegree K₀ at Kdeg
  have km : spatialDegree K₀=spatialDegree data.rootK := spatialDegree_extend jK _ data.rootK_ne
  have am : A.natDegree=(D.gj 2).natDegree := natDegree_map_eq_of_injective (jK).injective _
  simp only [cost,Finset.sum_sub_distrib,←Finset.mul_sum,←Nat.cast_sum,aDeg,am,Kdeg,km] at spent
  omega


/-- Integrality makes the allowance nine too small to fund a pole at a simple
    site. Only a zero site can fund one pole of the determinant square root. -/
theorem NativePureSquareData.root_degree_lower6430 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (data : NativePureSquareData S p q r) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) (small : ∀ i, D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    -(D.n0:ℤ)≤spatialDegree data.rootK := by
  let K₀ := extend jK data.rootK
  let dom := (Finset.univ : Finset I).map nativeDomainEmbedding
  let support := (ratModel K₀).num.roots.toFinset∪(ratModel K₀).denom.roots.toFinset
  let all := dom∪support
  have original (i : I) : -(if D.k i=0 then (1:ℤ) else 0) ≤ ord (nativeDomainEmbedding i) K₀ := by
    have e := native_pure_square_original_charge data bn qn p2 q2 r2 i (small i) (primitive i)
    change _ ≤ ord (jK (BinaryIRSProfile.domain i)) (extend jK data.rootK)
    rw [ord_extend jK _ _ data.rootK_ne]
    dsimp only at e
    unfold pureSquareSiteAllowance at e
    split_ifs at e ⊢ <;> omega
  have sumOrig : -(D.n0:ℤ)≤∑ x∈dom,ord x K₀ := by
    have iden : (∑ i : I, -(if D.k i=0 then (1:ℤ) else 0))= -(D.n0:ℤ) := by
      simp only [Finset.sum_neg_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
        Finset.sum_const,nsmul_eq_mul,mul_one]
      unfold n0
      ring
    unfold dom
    rw [Finset.sum_map,←iden]
    exact Finset.sum_le_sum (fun i _ => original i)
  have sumExtra : 0≤∑ x∈all\dom,ord x K₀ := by
    apply Finset.sum_nonneg
    intro x hx
    have h (i : I) : jK (BinaryIRSProfile.domain i)≠x := fun he =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
    have ec := native_pure_square_exterior_charge data bn qn r2 x h
    unfold K₀
    omega
  have deg := sum_ord_eq_intDegree K₀ all (Finset.subset_union_left.trans Finset.subset_union_right)
      (Finset.subset_union_right.trans Finset.subset_union_right)
  change (∑ x∈all,ord x K₀)=spatialDegree K₀ at deg
  rw [←spatialDegree_extend jK _ data.rootK_ne,←deg,
    ←Finset.sum_sdiff (show dom⊆all from Finset.subset_union_left)]
  exact le_add_of_nonneg_of_le sumExtra sumOrig

theorem NativePureSquareData.odd_degree_budget6434 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (data : NativePureSquareData S p q r) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) (small : ∀ i, D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree : ℤ) ≤
      spatialDegree data.rootK + 2 * (D.n0:ℤ) + D.n1 := by
  let A := (D.gj 2).map jK
  let K₀ := extend jK data.rootK
  let dom := (Finset.univ : Finset I).map nativeDomainEmbedding
  let support := A.roots.toFinset ∪ ((ratModel K₀).num.roots.toFinset ∪ (ratModel K₀).denom.roots.toFinset)
  let all := dom ∪ support
  let odd (x : L) := (A.rootMultiplicity x:ℤ) % 2
  let cost (x : L) := odd x - ord x K₀
  let price (i : I) := (if D.k i=0 then (2:ℤ) else 0) + (if D.k i=1 then (1:ℤ) else 0)
  have original (i : I) : cost (nativeDomainEmbedding i) ≤ price i := by
    have e := native_pure_square_original_charge data bn qn p2 q2 r2 i (small i) (primitive i)
    change (A.rootMultiplicity (jK (BinaryIRSProfile.domain i)):ℤ) % 2 -
      ord (jK (BinaryIRSProfile.domain i)) (extend jK data.rootK) ≤ _
    unfold A price
    rw [←eq_rootMultiplicity_map (jK).injective, ord_extend jK _ _ data.rootK_ne]
    dsimp only at e
    unfold pureSquareSiteAllowance at e
    split_ifs at e ⊢ <;> omega
  have sumOrig : (∑ x∈dom,cost x) ≤ 2*(D.n0:ℤ) + D.n1 := by
    have iden : (∑ i : I, price i) = 2*(D.n0:ℤ) + D.n1 := by
      simp only [price, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      unfold n0 n1
      ring
    unfold dom
    rw [Finset.sum_map, ←iden]
    exact Finset.sum_le_sum (fun i _ => original i)
  have sumExtra : (∑ x∈all\dom,cost x) ≤ 0 := by
    apply Finset.sum_nonpos
    intro x hx
    have h (i : I) : jK (BinaryIRSProfile.domain i)≠x := fun he =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,he⟩)
    have ec := native_pure_square_exterior_charge data bn qn r2 x h
    change 3*(A.rootMultiplicity x:ℤ) ≤ 10*ord x K₀ at ec
    dsimp only [cost,odd]
    omega
  have spent : (∑ x∈all,cost x) ≤ 2*(D.n0:ℤ) + D.n1 := by
    rw [←Finset.sum_sdiff (show dom⊆all from Finset.subset_union_left)]
    omega
  have deg := sum_ord_eq_intDegree K₀ all
    (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  change (∑ x∈all,ord x K₀) = spatialDegree K₀ at deg
  have osum : (∑ x∈all,odd x) =
      ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) := by
    have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero all
      (Finset.subset_union_left.trans Finset.subset_union_right)
    rw [h,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [odd,A]
    omega
  unfold cost at spent
  rw [Finset.sum_sub_distrib,osum,deg] at spent
  rw [←spatialDegree_extend jK _ data.rootK_ne]
  change _ ≤ spatialDegree K₀ + _ + _
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlacePureSquareFinite6407

-- Source unit GateOrdinaryLabels6407.lean
section UnitOfGateOrdinaryLabels6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GateOrdinary

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor
open B6407Table4Common B6407NativeLabelAssembly
open B6407GradedTailSource B6407GradedTailInterpolation
open BCHKSSubstitutionVanish P64LineOrder
open B6401FactorBound (G_val)
open B6407HybridP64 (A linePow eval_linePow arklibBoundPowQ)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5600
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

noncomputable def count (k : I→ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i => k i=j).card

def DeterminantGate {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  3*f.WF-8*wY+1<2*(∑ i : I,KerD45Data.detOrd (f.k i))

def FourthGate {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  7*f.WF+2097152+8<8*(count f.k 2+2*count f.k 3)+23*wY

theorem sum_by_k {I₀ : Type*} [DecidableEq I₀] (s : Finset I₀) (k : I₀→ℕ)
    (cap : ∀ i,k i≤3) (p : ℕ→ℕ) :
    (∑ i∈s,p (k i))=
      (s.filter fun i => k i=0).card*p 0+(s.filter fun i => k i=1).card*p 1+
      (s.filter fun i => k i=2).card*p 2+(s.filter fun i => k i=3).card*p 3 := by
  have split (i : I₀) : p (k i)=(if k i=0 then p 0 else 0)+(if k i=1 then p 1 else 0)+
      (if k i=2 then p 2 else 0)+(if k i=3 then p 3 else 0) := by
    have v := cap i
    have vv : k i=0 ∨ k i=1 ∨ k i=2 ∨ k i=3 := by omega
    rcases vv with h|h|h|h <;> simp [h]
  simp only [split,Finset.sum_add_distrib]
  simp [Finset.sum_ite,nsmul_eq_mul]

private theorem filter_card {J₀ : Type*} (s : Finset J₀) (p q : J₀→Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ i,p i↔q i) :
    (s.filter p).card=(s.filter q).card := by
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,h i]

theorem same_counts {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (kcap : ∀ i,f.k i≤3) :
    d.D.n0=count f.k 0 ∧ d.D.n1=count f.k 1 ∧ d.D.n2=count f.k 2 ∧ d.D.n3=count f.k 3 := by
  have fx (i : I) : d.D.k i=f.k i := congrFun d.orders i
  unfold KerD45Data.n0 KerD45Data.n1 KerD45Data.n2 KerD45Data.n3 count
  refine ⟨filter_card _ _ _ (fun i => by rw [fx i]),
    filter_card _ _ _ (fun i => by rw [fx i]),filter_card _ _ _ (fun i => by rw [fx i]),
    filter_card _ _ _ (fun i => by rw [fx i]; have h := kcap i; omega)⟩

theorem forced_a3 {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (kcap : ∀ i,f.k i≤3) :
    d.D.a3=d.D.n3 := by
  have cap (i : I) : d.D.k i≤3 := by rw [d.orders]; exact kcap i
  unfold KerD45Data.a3 KerD45Data.n3
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨And.right,fun h => ⟨d.forcedFits i (by have e := cap i; omega),h⟩⟩

theorem fit_counts_sum {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az) (kcap : ∀ i,f.k i≤3)
    (m : ℕ→ℕ) :
    (∑ i∈Az,m (f.k i))=d.D.a0*m 0+d.D.a1*m 1+d.D.a2*m 2+d.D.n3*m 3 := by
  have cap (i : I) : d.D.k i≤3 := by rw [d.orders]; exact kcap i
  have z3 := forced_a3 d kcap
  have eq3 : (d.D.Az.filter (fun i => d.D.k i=3)).card=d.D.a3 := by
    unfold KerD45Data.a3
    exact filter_card _ _ _ (fun i => by have h := cap i; omega)
  have e : (∑ i∈Az,m (f.k i))=∑ i∈d.D.Az,m (d.D.k i) :=
    congrArg₂ (fun (S : Finset I) (k : I→ℕ) => ∑ i∈S,m (k i)) d.fitSet.symm d.orders.symm
  have eq0 : (d.D.Az.filter (fun i => d.D.k i=0)).card=d.D.a0 := by
    unfold KerD45Data.a0
    exact filter_card _ _ _ (fun _ => Iff.rfl)
  have eq1 : (d.D.Az.filter (fun i => d.D.k i=1)).card=d.D.a1 := by
    unfold KerD45Data.a1
    exact filter_card _ _ _ (fun _ => Iff.rfl)
  have eq2 : (d.D.Az.filter (fun i => d.D.k i=2)).card=d.D.a2 := by
    unfold KerD45Data.a2
    exact filter_card _ _ _ (fun _ => Iff.rfl)
  rw [e,sum_by_k d.D.Az d.D.k cap m,eq0,eq1,eq2,eq3,z3]

theorem determinant_sum (k : I→ℕ) (cap : ∀ i,k i≤3) :
    (∑ i : I,KerD45Data.detOrd (k i))=count k 2*2+count k 3*5 := by
  have h := sum_by_k (Finset.univ : Finset I) k cap KerD45Data.detOrd
  have e0 : KerD45Data.detOrd 0=0 := by decide
  have e1 : KerD45Data.detOrd 1=0 := by decide
  have e2 : KerD45Data.detOrd 2=2 := by decide
  have e3 : KerD45Data.detOrd 3=5 := by decide
  simpa only [count,e0,e1,e2,e3,Nat.mul_zero,Nat.zero_add] using h

end ProximityPrize.SubmissionBinaryLower.B6407GateOrdinary
end UnitOfGateOrdinaryLabels6407

-- Source unit GateOrdinarySmallLabels6407.lean
section UnitOfGateOrdinarySmallLabels6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407SmallGateOrdinary

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor
open B6407Table4Common B6407NativeLabelAssembly
open B6407GradedTailSource B6407GradedTailInterpolation
open B6401FactorBound (G_val)
open B6407HybridP64 (A arklibBoundPowQ)
open B6407GateOrdinary (count sum_by_k same_counts forced_a3 fit_counts_sum determinant_sum DeterminantGate FourthGate)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- Native geometric region left by the short-degree ordinary ticket. -/
structure Geometry {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop where
  determinant : DeterminantGate f
  fourth : 7*f.WF+2097152+8 < 8*(count f.k 2+2*count f.k 3)+3*count f.k 3+23*wY
  plane : (f.WF-5242874)+2*(count f.k 0+count f.k 1)<469000
  plane6408 : (f.WF-5242874)+2*(count f.k 0+count f.k 1)<464600
  middle38 : 1000*(f.WF-5242874)+1360*(count f.k 0+count f.k 1) ≤ 305600000+1051*count f.k 3
  short39 : 1000*(f.WF-5242874)+1310*(2*count f.k 0+count f.k 1) ≤ 299175000+1195*count f.k 3
  tight42 : 1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1) ≤ 300175000+1142*count f.k 3
  height : (f.WF-5242874)+(count f.k 0+count f.k 1)<524288
  ramification : 5*(f.WF-5242874)+6*(count f.k 0+count f.k 1)<2*1048576

/-- The sharper low-order gate used in the native determinant comparison. -/
def DerivativeGate {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  3*(f.WF-5242874)+4*(count f.k 0+count f.k 1)<1048576+count f.k 3

end ProximityPrize.SubmissionBinaryLower.B6407SmallGateOrdinary
end UnitOfGateOrdinarySmallLabels6407

-- Source unit NativePlaceLowRepresentative6407.lean
section UnitOfNativePlaceLowRepresentative6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data
open B6407NativeLabelAssembly B6407P0Profile B6407ScaledShearPullback B6407TerminalResultant
open B6401Params B6401FactorBound B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 1700000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]

theorem native_representative_beta_gates {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (native : NativeAt f z P Az)
    (low : GeometricRepresentative native) (geometry : B6407SmallGateOrdinary.Geometry f) :
    7*native.D.W_F+2097152+8<8*(native.D.n2+2*native.D.n3)+3*native.D.n3+23*wY ∧
      native.D.W_F+1-5*wY+2*(native.D.n0+native.D.n1)<469000 := by
  have cap (i : I) : f.k i≤3 := native.orders ▸ low.orderCap i
  have hs := B6407GateOrdinary.same_counts native cap
  constructor
  · rw [native.weight,hs.2.2.1,hs.2.2.2]
    exact geometry.fourth
  · rw [native.weight,hs.1,hs.2.1]
    have pl := geometry.plane
    norm_num [wY]
    omega

/-- The actual low representative supplies all geometry and fit-slack
inputs to the 27-fold reduced-leading bound. -/
theorem low_representative_odd_degree_bound {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (native : NativeAt f z P Az)
    (low : LowRepresentative native) (geometry : B6407SmallGateOrdinary.Geometry f)
    (S : KerD45Syzygy native.D) (p0 : S.P0=0) (bn : native.D.gj 1≠0) :
    let D := native.D
    let slack := min 61000
      (G_val D.W_F D.k D.Az-((D.Az.filter (fun i => D.k i=0)).card : ℤ)).toNat
    27*((denominator (D.gj 2)).natDegree : ℤ) ≤
      2*(9*(D.W_F : ℤ)-25*(wY : ℤ)+5-11*2097152+11*D.n0+10*D.n1-18*D.n3)+
        7*((D.W_F+1-5*wY : ℕ) : ℤ)+10*slack+20*D.n0-4*D.n1+
        16*(nativeFiniteOneSites D).card+16*(nativeExceptionalTwoSites D).card+20*D.n3 := by
  let D := native.D
  obtain ⟨highGate,planeGate⟩ := native_representative_beta_gates native low geometry
  let g := (G_val D.W_F D.k D.Az-((D.Az.filter (fun i => D.k i=0)).card : ℤ)).toNat
  have sx : D.W_F-wY+1-fitLoad D≤g := fit_slack_le_signed_gap D
  have gy : g≤61000 := by
    have hi := low.gapHi
    change G_val D.W_F D.k D.Az≤61000 at hi
    unfold g
    omega
  exact native_zero_P0_profile_odd_bound S p0 bn low.orderCap (fun i _ => native.primitiveFibre i)
    highGate planeGate _ (le_min (sx.trans gy) sx)



theorem native_representative_marker_sites {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (native : NativeAt f z P Az) :
    nativeFiniteOneSites native.D =
        Finset.univ.filter (fun i => f.k i=1 ∧ B6407LabelFibre.exceptional f i) ∧
      nativeExceptionalTwoSites native.D =
        Finset.univ.filter (fun i => f.k i=2 ∧ B6407LabelFibre.exceptional f i) := by
  constructor
  · ext i
    simp only [nativeFiniteOneSites,Finset.mem_filter,Finset.mem_univ,true_and,native.orders,native.slopeFibre]
  · rw [nativeExceptionalTwoSites_fibre]
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,native.orders,native.slopeFibre]


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceLowRepresentative6407

-- Source unit NativePlacePureSquareLow6407.lean
section UnitOfNativePlacePureSquareLow6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407P0Profile B6407ScaledShearPullback B6407ExteriorNative B6407NativeLabelAssembly
open B6401Params B6401FactorBound B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 2000000
set_option Elab.async false

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

theorem native_all_exceptional_count (D : KerD45Data) :
    (exceptionalSites D).card≤(nativeExceptionalTwoSites D).card+D.n0+D.n1+D.n3 := by
  let nonTwo := (Finset.univ : Finset I).filter fun i => ¬D.k i=2
  have sub : exceptionalSites D\nativeExceptionalTwoSites D⊆nonTwo := by
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => b (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h,(Finset.mem_filter.mp a).2⟩)⟩
  have h := (Finset.card_le_card_sdiff_add_card (s:=exceptionalSites D)
    (t:=nativeExceptionalTwoSites D))
  have cnt := Finset.card_le_card sub
  have part := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset I)) (fun i => D.k i=2)
  have n := D.n_sum_eq_N
  change D.n0+D.n1+D.n2+D.n3=2097152 at n
  rw [Finset.card_univ,BinaryIRSProfile.card_index] at part
  have eq : ((Finset.univ : Finset I).filter fun i => D.k i=2).card=D.n2 := by
    unfold n2
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter]
  rw [eq] at part
  change D.n2+nonTwo.card=2097152 at part
  omega


private theorem tax_from_orders (tax wf ex E n0 n1 n2 n3 u1 u2 u3 gap origin : ℤ)
    (bound : 15*tax+origin≤9*wf-26214370+5*(wf-5242874)+10*ex+5*gap)
    (orders : origin+3*u1+5*u2+5*u3=4*n1+16*n2+34*n3)
    (exterior : ex≤E+n0+n1+n3) :
    15*tax≤9*wf-26214370+5*(wf-5242874)+10*(E+n0+n1+n3)+5*gap-
      4*n1-16*n2-34*n3+3*u1+5*u2+5*u3 := by omega

set_option maxHeartbeats 500000 in
/-- The 15-fold tax estimate in the exact signed native profile variables. -/
theorem native_pure_square_tax {D : KerD45Data} (S : KerD45Syzygy D) (p0 : S.P0=0)
    (high : 7*D.W_F+2097152+8<8*(D.n2+2*D.n3)+3*D.n3+23*wY) (small : ∀ i,D.k i≤3) :
    15*((denominator (D.gj 2)).natDegree:ℤ)≤
      9*(D.W_F:ℤ)-26214370+5*((D.W_F:ℤ)-5242874)+
        10*((nativeExceptionalTwoSites D).card+D.n0+D.n1+D.n3:ℕ)+
        5*(G_val D.W_F D.k D.Az-D.a0)-4*D.n1-16*D.n2-34*D.n3+
        3*S.n1U+5*S.n2U+5*S.n3U := by
  obtain ⟨κ,_,_,gate⟩ := order46_profile S (native_hasse_budget_of_profile S high)
  have h := exterior_content_denominator_signed_bound S p0 κ gate
  have o := native_original_resultant_sum_small S small
  have ex := native_all_exceptional_count D
  have base := D.hWF_lo
  change 5242875≤D.W_F+1 at base
  have gap := gap_native D
  have fit := D.a1_3a2_5a3_le
  change D.a1+3*D.a2+5*D.a3≤D.W_F-1048575+1 at fit
  have nn : 0≤G_val D.W_F D.k D.Az-(D.a0:ℤ) := by rw [gap]; push_cast; omega
  have a0 : (D.Az.filter fun i => D.k i=0).card=D.a0 := by unfold a0; rfl
  rw [a0] at h
  have hs : (15*((denominator (D.gj 2)).natDegree:ℤ))+(∑ i : I,originalOrder S i :ℕ) ≤
      (9*D.W_F-25*wY+5:ℕ)+5*(D.W_F-5242874:ℕ)+10*(exceptionalSites D).card+
        5*((G_val D.W_F D.k D.Az-D.a0).toNat:ℕ) := by exact_mod_cast h
  rw [Int.toNat_of_nonneg nn] at hs
  simp only [show wY=1048575 from rfl,show (25*1048575:ℕ)=26214375 by decide] at hs
  have lower1 : 26214375≤9*D.W_F := by omega
  have lower2 : 5242874≤D.W_F := by omega
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_sub lower1,Nat.cast_sub lower2,Nat.cast_ofNat] at hs
  have oz := congrArg (fun n : ℕ => (n:ℤ)) o
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat] at oz
  have ez := Int.ofNat_le.mpr ex
  simp only [Nat.cast_add] at ez
  simp only [Nat.cast_add]
  exact tax_from_orders _ _ _ _ _ _ _ _ _ _ _ _ _ (by linarith only [hs]) oz ez

/-- The genuine pure-square branch at a low representative supplies the
finite-place charge and all actual square-root inputs to the Table 4B rows. -/
theorem low_representative_pure_square_rows {u₀ u₁ : I→K} {seedPower : ℕ} {f : Model u₀ u₁ seedPower}
    {z : K} {P : K[X]} {Az : Finset I} (native : NativeAt f z P Az)
    (low : LowRepresentative native) (geometry : B6407SmallGateOrdinary.Geometry f)
    (S : KerD45Syzygy native.D) (p0 : S.P0=0) (bn : native.D.gj 1≠0)
    (flat : rationalDerivative (nativeBetaCoefficient native.D)=0) :
    let D := native.D
    ∃ p q r : K[X], ∃ data : NativePureSquareData S p q r,
      q≠0 ∧ S.M21≠0 ∧ p^2=(D.gj 2*D.gj 0).derivative ∧
      q^2=(D.gj 2*D.gj 1).derivative ∧ r^2=(D.gj 1*D.gj 0).derivative ∧
      2*(q.natDegree:ℤ)=((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152 ∧
      3*((D.gj 2).natDegree:ℤ)≤10*spatialDegree data.rootK+
        9*((D.n0+D.n1:ℕ):ℤ)+4*D.n0-27*D.n3 := by
  obtain ⟨hi,width⟩ := native_representative_beta_gates native low geometry
  obtain ⟨p,q,r,qn,p2,q2,r2⟩ := native_wronskian_square_roots bn width
  obtain ⟨data⟩ := native_pure_square_data S p0 hi p q r qn p2 q2 r2 flat
  exact ⟨p,q,r,data,qn,native_M21_nonzero_of_middle S bn width,p2,q2,r2,data.q_degree bn qn,
    data.finite_degree_bound bn qn p2 q2 r2 low.orderCap native.primitiveFibre⟩

theorem native_pure_square_derivative_gate {u₀ u₁ : I→K} {q : ℕ} {f : Model u₀ u₁ q}
    {z : K} {P : K[X]} {Az : Finset I} (native : NativeAt f z P Az)
    (low : GeometricRepresentative native) (gate : B6407SmallGateOrdinary.DerivativeGate f) :
    3*(native.D.W_F-5242874)+4*(native.D.n0+native.D.n1)<1048576+native.D.n3 := by
  obtain ⟨e0,e1,_,e3⟩ := B6407GateOrdinary.same_counts native (native.orders ▸ low.orderCap)
  rw [native.weight,e0,e1,e3]
  exact gate


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlacePureSquareLow6407

-- Source unit NativePlaceGeneralDerivativeClosure6407.lean
section UnitOfNativePlaceGeneralDerivativeClosure6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data
open B6407TerminalResultant B6407ExteriorNative B6407NativeLabelAssembly B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6900

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn : planeMap Ndom≠0 := nz _ (fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega)

private theorem differentiated_degree_contradiction (t l a φ d k ε r b v : ℤ)
    (strict : 3*t+4*l<1048576+v) (finite : 1048576+v+φ≤b+d+4*l)
    (acap : a≤t) (φcap : φ≤t) (dcap : d≤t+φ) (kcap : k+ε+5≤2*t) (ε0 : 0≤ε)
    (degree : b≤φ+t-4 ∨ b≤2*φ+2*ε-2)
    (polar : b≤k ∨ (b≤2*a+4*r ∧ 2*r+d≤k-1)) : False := by
  rcases polar with kB | ⟨pB,rB⟩
  · omega
  rcases degree with e|e
  · omega
  · omega

theorem native_shifted_degree_max {D : KerD45Data} (S : KerD45Syzygy D)
    (q r : K[X]) (qn : q≠0) (un : nativeShiftedQuotient S q r≠0)
    (degq : (q.natDegree:ℤ)=1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D)))
    (capr : (r.natDegree:ℤ)≤(D.W_F:ℤ)-5242874+3*wY-1) :
    let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
    let t := (D.W_F:ℤ)-5242874
    let ε := max 0 (spatialDegree (planeValue S)-wY)
    let E₀ := spatialDegree (planeMap q*nativeShiftedQuotient S q r)
    E₀≤φ+t-4 ∨ E₀≤2*φ+2*ε-2 := by
  let v := planeValue S
  let p := planeMap r+planeMap q*v^2
  have pn : p≠0 := fun z => un (by change p/(planeMap Ndom)^2=0; rw [z,zero_div])
  have de : spatialDegree (planeMap q*nativeShiftedQuotient S q r)=
      (q.natDegree:ℤ)+spatialDegree p-4194304 := by
    rw [spatialDegree_mul (nz _ qn) un,spatialDegree_algebraMap]
    change (q.natDegree:ℤ)+spatialDegree (p/(planeMap Ndom)^2)=_
    rw [spatialDegree_div pn (pow_ne_zero _ Mn),spatialDegree_pow Mn,spatialDegree_algebraMap,locator_degree]
    norm_num
    ring
  dsimp only
  rw [de]
  have nn : (wY:ℤ)=1048575 := by decide
  have hp : spatialDegree p≤r.natDegree ∨
      spatialDegree p≤q.natDegree+2*spatialDegree v := by
    by_cases vn : v=0
    · left
      unfold p
      rw [vn,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,spatialDegree_algebraMap]
    · have h := spatialDegree_add_le pn
      change spatialDegree p≤max (spatialDegree (planeMap r)) (spatialDegree (planeMap q*v^2)) at h
      rw [spatialDegree_algebraMap,spatialDegree_mul (nz _ qn) (pow_ne_zero _ vn),
        spatialDegree_algebraMap,spatialDegree_pow vn] at h
      exact le_max_iff.mp h
  rcases hp with first|second
  · left; omega
  · right
    have h := le_max_right (0:ℤ) (spatialDegree v-wY)
    change (q.natDegree:ℤ)+spatialDegree p-4194304≤
      2*spatialDegree (rationalOdd (nativeBetaCoefficient D))+
        2*max 0 (spatialDegree v-wY)-2
    linarith only [second,h,degq,nn]

theorem native_r_wronskian_degree_cap {D : KerD45Data} (S : KerD45Syzygy D)
    (r : K[X]) (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    (r.natDegree:ℤ)≤(D.W_F:ℤ)-5242874+3*wY-1 := by
  have w : (wY:ℤ)=1048575 := by decide
  have ht := D.hWF_lo
  change 5242875≤D.W_F+1 at ht
  by_cases rz : r=0
  · rw [rz,natDegree_zero,Nat.cast_zero]
    omega
  have h := native_wronskian_cap_with_excess S 1 0 r rz r2
  change 2*(r.natDegree:ℤ)+max 0 (spatialDegree (planeValue S)-wY)≤
    2*(D.W_F:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at h
  have e := le_max_left (0:ℤ) (spatialDegree (planeValue S)-wY)
  omega

/-- The native derivative gate eliminates every genuine nonzero-P₀
specialization for which the differentiated product is nonzero. -/
theorem native_differentiated_branch_excluded {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (R T : E) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
    (gate : 3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+(D.n3:ℤ))
    (ds : nativeDifferentiatedProduct D q≠0) : False := by
  let t : ℤ := (D.W_F:ℤ)-5242874
  let l : ℤ := (D.n0+D.n1:ℕ)
  let a : ℤ := (D.gj 2).natDegree
  let ε := max 0 (spatialDegree (planeValue S)-wY)
  let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
  let d := spatialDegree (nativeDifferentiatedProduct D q)
  let k := nativeDeterminantValue p q r
  let U := nativeShiftedQuotient S q r
  let E₀ := planeMap q*U
  have On : rationalOdd (nativeBetaCoefficient D)≠0 :=
    fun z => ds (by unfold nativeDifferentiatedProduct; rw [z,mul_zero,general_derivative_zero])
  have qdeg := native_nonsquare_q_degree bn q qn q2 width On
  have kN : k≠0 := native_determinant_nonzero S p q r p2 q2 r2
  have uN : U≠0 := native_shifted_quotient_nonzero S p0 q r q2 r2
  have EN : E₀≠0 := mul_ne_zero (nz _ qn) uN
  have Efinite : 1048576+(D.n3:ℤ)+φ≤spatialDegree E₀+d+4*l :=
    native_differentiated_pole_degree S p0 bn p q r qn p2 q2 r2 R T norm ds cap width
  have dcap : d≤t+φ := native_differentiated_degree_upper bn q q2 ds
  have A := D.natDegree_gj_le 2
  change (D.gj 2).natDegree≤D.W_F+1-5242875 at A
  have wf := D.hWF_lo
  change 5242875≤D.W_F+1 at wf
  have acap : a≤t := by unfold a t; omega
  have t0 : 0≤t := by unfold t; omega
  have fdeg := native_beta_coefficient_degree bn
  have df : rationalDerivative (nativeBetaCoefficient D)=(rationalOdd (nativeBetaCoefficient D))^2 := rfl
  have hΦ := rational_derivative_spatial_degree_le _ (df.symm ▸ pow_ne_zero 2 On)
  rw [df,spatialDegree_pow On] at hΦ
  change 2*φ≤spatialDegree (nativeBetaCoefficient D)-1 at hΦ
  change spatialDegree (nativeBetaCoefficient D)≤2*t-2 at fdeg
  have phicap : φ≤t := by omega
  have kcap : spatialDegree k+ε+5≤2*t := by
    have h := native_wronskian_quotient_cap S kN p2 q2 r2
    change spatialDegree k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at h
    unfold t
    omega
  have rcap : (r.natDegree:ℤ)≤t+3*wY-1 := by
    have wg : (wY:ℤ)=1048575 := by decide
    by_cases rz : r=0
    · rw [rz,natDegree_zero,Nat.cast_zero]
      omega
    have h := native_wronskian_cap_with_excess S 1 0 r rz r2
    change 2*(r.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(1:ℤ)*wY-2*(0:ℤ)*wY-2*wY at h
    have e : 0≤ε := le_max_left _ _
    unfold t
    omega
  have Emax : spatialDegree E₀≤φ+t-4 ∨ spatialDegree E₀≤2*φ+2*ε-2 :=
    native_shifted_degree_max S q r qn uN qdeg rcap
  have relation : E₀=k+planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4 :=
    native_shifted_main_polar_relation S p q r p2 q2 r2 R T norm
  have polar : spatialDegree E₀≤spatialDegree k ∨
      (spatialDegree E₀≤2*a+4*spatialDegree R ∧ 2*spatialDegree R+d≤spatialDegree k-1) := by
    by_cases Rn : R=0
    · left
      rw [relation,Rn,zero_pow (by decide : (4:ℕ)≠0),mul_zero,add_zero]
    · let lam := planeMap (C (Ndom.coeff 1))
      have ln : lam≠0 := nz _ (C_ne_zero.mpr locator_structure.2.1)
      have an : planeMap (D.gj 2)≠0 := nz _ D.g2_ne_zero
      have b := spatialDegree_add_le (relation ▸ EN)
      rw [←relation,spatialDegree_mul (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ Rn)] at b
      rw [spatialDegree_mul ln (pow_ne_zero _ an),spatialDegree_pow an,spatialDegree_pow Rn,
        spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add] at b
      have B := le_max_iff.mp b
      rcases B with h|h
      · exact Or.inl h
      · right
        refine ⟨?_,native_differentiated_polar_cap S p q r p2 q2 r2 R T norm ds Rn⟩
        exact h
  exact differentiated_degree_contradiction t l a φ d (spatialDegree k) ε (spatialDegree R)
    (spatialDegree E₀) (D.n3:ℤ) gate Efinite acap phicap dcap kcap (le_max_left _ _) Emax polar


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceGeneralDerivativeClosure6407

-- Source unit NativePlaceFlatWronskianLocal6407.lean
section UnitOfNativePlaceFlatWronskianLocal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 6300

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

private theorem flat_division (a b : E) (bn : b≠0)
    (ha : rationalDerivative a=0) (hb : rationalDerivative b=0) :
    rationalDerivative (a/b)=0 := by
  rw [rationalDerivative_div _ _ bn,ha,hb,zero_mul,mul_zero,add_zero,zero_div]

private theorem flat_middle_derivative (b a q p M j v f O : E)
    (qn : q≠0) (Mn : M≠0) (an : a≠0)
    (line : q*v+p=M*j) (ab : a*b=M*f)
    (flatJ : rationalDerivative (j/a)=0) (flatQ : rationalDerivative q=0)
    (fh : rationalDerivative f=O^2) :
    rationalDerivative (b*v)=rationalDerivative (b*p/q)+M^2*(j/a/q)*O^2 := by
  let w := M^2*(j/a/q)
  have pl : q*v=M*j+p := by
    rw [←line,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have bv : b*v=b*p/q+w*f := by
    have k : b*v=b*p/q+M*b*j/q := by
      rw [←add_div,eq_div_iff qn]
      linear_combination b*pl
    rw [k]
    unfold w
    field_simp
    linear_combination M*j*ab
  have wf : rationalDerivative w=0 := by
    unfold w
    rw [rationalDerivative_mul,rationalDerivative_square,
      flat_division _ _ qn flatJ flatQ,zero_mul,mul_zero,add_zero]
  rw [bv,rationalDerivative_add,rationalDerivative_mul,wf,fh,zero_mul,zero_add]

private theorem flat_middle_order (x : F) {a b q p M j v f O : E}
    (an : a≠0) (bn : b≠0) (qn : q≠0) (Mn : M≠0) (jn : j≠0) (On : O≠0)
    (line : q*v+p=M*j) (ab : a*b=M*f) (fh : rationalDerivative f=O^2)
    (flatJ : rationalDerivative (j/a)=0) (flatQ : rationalDerivative q=0)
    (pmin c : ℤ) (contact : rationalDerivative (b*v)=0 ∨ c≤ord x (rationalDerivative (b*v)))
    (pOrd : p=0 ∨ pmin≤ord x p) :
    min (c-2*ord x M-ord x j+ord x a+ord x q)
      (ord x f+pmin-ord x M-ord x j-1)≤2*ord x O := by
  let W := M^2*(j/a/q)*O^2
  have Wn : W≠0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ Mn)
    (div_ne_zero (div_ne_zero jn an) qn)) (pow_ne_zero _ On)
  have fn : f≠0 := fun z => mul_ne_zero an bn (by rw [ab,z,mul_zero])
  have d := flat_middle_derivative b a q p M j v f O qn Mn an line ab flatJ flatQ fh
  have Wf : W=rationalDerivative (b*v)+rationalDerivative (b*p/q) := by
    change W=rationalDerivative (b*v)+_
    rw [d,add_comm (rationalDerivative (b*p/q)) _,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  let t := ord x b+pmin-ord x q-1
  have B : rationalDerivative (b*p/q)=0 ∨ t≤ord x (rationalDerivative (b*p/q)) := by
    by_cases e : rationalDerivative (b*p/q)=0
    · exact Or.inl e
    have pn : p≠0 := fun z => e (by rw [z,mul_zero,zero_div,general_derivative_zero])
    have h := rational_derivative_lower_order x (div_ne_zero (mul_ne_zero bn pn) qn) e
    rw [ord_div x (mul_ne_zero bn pn) qn,ord_mul x bn pn] at h
    have p := pOrd.resolve_left pn
    exact Or.inr (by unfold t; omega)
  have charge := general_ord_add_lower x (Wf ▸ Wn) contact B
  rw [←Wf] at charge
  have cmp := congrArg (ord x) ab
  rw [ord_mul x an bn,ord_mul x Mn fn] at cmp
  have wOrd : ord x W=2*ord x M+ord x j-ord x a-ord x q+2*ord x O := by
    unfold W
    rw [ord_mul x (mul_ne_zero (pow_ne_zero _ Mn) (div_ne_zero (div_ne_zero jn an) qn)) (pow_ne_zero _ On),
      ord_mul x (pow_ne_zero _ Mn) (div_ne_zero (div_ne_zero jn an) qn),
      ord_pow x Mn,ord_div x (div_ne_zero jn an) qn,ord_div x jn an,ord_pow x On]
    simp only [Nat.cast_ofNat]
    ring
  rw [wOrd] at charge
  rcases le_total c t with h|h
  · rw [min_eq_left h] at charge
    exact (min_le_left _ _).trans (by omega)
  · rw [min_eq_right h] at charge
    exact (min_le_right _ _).trans (by unfold t at charge; omega)

private theorem ratio_controls_coefficient_order (x : F) {q f O ratio M lam : E}
    (qn : q≠0) (On : O≠0) (Mn : M≠0) (ln : lam≠0)
    (qRatio : q=O*ratio^2) (fRatio : lam*f=O^2*(M+ratio^4))
    (fn : f≠0) (M0 : 0≤ord x M) (lam0 : ord x lam=0) :
    (0≤ord x ratio → 2*ord x O≤ord x f) ∧ (ord x ratio<0 → ord x f=2*ord x q) := by
  have Ln : ratio≠0 := fun z => qn (by rw [qRatio,z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
  have sumN : M+ratio^4≠0 := fun z => mul_ne_zero ln fn (by rw [fRatio,z,mul_zero])
  have de := congrArg (ord x) fRatio
  rw [ord_mul x ln fn,lam0,zero_add,ord_mul x (pow_ne_zero _ On) sumN,ord_pow x On] at de
  have qe := congrArg (ord x) qRatio
  rw [ord_mul x On (pow_ne_zero _ Ln),ord_pow x Ln] at qe
  constructor
  · intro l0
    have z := min_le_ord_add x Mn (pow_ne_zero _ Ln) sumN
    rw [ord_pow x Ln] at z
    have e : 0≤min (ord x M) ((4:ℤ)*ord x ratio) := le_min M0 (by omega)
    have j := e.trans z
    omega
  · intro pole
    have a : ord x (ratio^4)<ord x M := by rw [ord_pow x Ln]; omega
    have z := (ord_add_of_lt x (pow_ne_zero _ Ln) Mn a).2
    rw [add_comm,ord_pow x Ln] at z
    omega

/-- At a genuine polar pole, both differentiated translated rows
bound the odd part. The lone simple low pole costs two units. -/
theorem flat_wronskian_pole_charge (x : F) {a b q p M j v f O ratio lam : E}
    (an : a≠0) (bn : b≠0) (qn : q≠0) (Mn : M≠0) (jn : j≠0) (On : O≠0) (ln : lam≠0)
    (line : q*v+p=M*j) (ab : a*b=M*f) (fh : rationalDerivative f=O^2)
    (flatJ : rationalDerivative (j/a)=0) (flatA : rationalDerivative (a*j/q)=0)
    (flatQ : rationalDerivative q=0)
    (qRatio : q=O*ratio^2) (fRatio : lam*f=O^2*(M+ratio^4))
    (Md : rationalDerivative M≠0) (Md0 : ord x (rationalDerivative M)=0) (lam0 : ord x lam=0)
    (e low : ℤ) (me : ord x M=e) (ec : (e=0 ∧ low=0) ∨ e=1 ∧ (low=0 ∨ low=1))
    (O0 : 0≤ord x O) (jp : ord x j<0)
    (θb : -ord x j≤ord x q+low)
    (ca : rationalDerivative (a*v)=0 ∨ 0≤ord x (rationalDerivative (a*v)))
    (cb : rationalDerivative (b*v)=0 ∨ 2*(e-low)≤ord x (rationalDerivative (b*v)))
    (pOrd : -ord x j>low → p=0 ∨ -ord x j+e-2*low≤ord x p) :
    2*(-ord x j)≤ord x O+2*low := by
  let σ := -ord x j
  by_cases simple : σ≤low
  · change 2*σ≤ord x O+2*low
    omega
  have po := pOrd (by exact lt_of_not_ge simple)
  have strict : p=0 ∨ ord x j<ord x p-1 := po.imp_right (by
    change σ+e-2*low≤_ → _
    have hs : 0<σ := by unfold σ; omega
    rcases ec with h|⟨h,c⟩
    · omega
    · rcases c with h|h <;> omega)
  have alpha := square_polar_leading_order x an qn jn line flatA Md Md0 ca strict
  have b := flat_middle_order x an bn qn Mn jn On line ab fh flatJ flatQ
    (σ+e-2*low) (2*(e-low)) cb po
  rw [me] at b
  let b₁ := 2*(e-low)-2*e-ord x j+ord x a+ord x q
  let b₂ := ord x f+(σ+e-2*low)-e-ord x j-1
  change min b₁ b₂≤2*ord x O at b
  have fn : f≠0 := fun z => mul_ne_zero an bn (by rw [ab,z,mul_zero])
  have e0 : 0≤e := by rcases ec with h|h <;> omega
  have fo := ratio_controls_coefficient_order x qn On Mn ln qRatio fRatio fn (me.symm ▸ e0) lam0
  rcases le_total b₁ b₂ with h|h
  · rw [min_eq_left h] at b
    unfold b₁ at b
    unfold σ at simple
    omega
  · rw [min_eq_right h] at b
    unfold b₂ at b
    by_cases L0 : 0≤ord x ratio
    · have z := fo.1 L0
      change ord x O+2*low≥2*σ
      have ss : σ≥low+1 := by omega
      unfold σ at b ss ⊢
      omega
    · have z := fo.2 (lt_of_not_ge L0)
      rw [z] at b
      change 2*σ≤ord x O+2*low
      unfold σ at b ⊢
      omega

/-- The three translated contact orders give the polar denominator charge
and the lower order used for the p-row derivative. -/
theorem flat_wronskian_contact_thresholds (x : F) {q p M j v : E}
    (qn : q≠0) (Mn : M≠0) (jn : j≠0) (line : q*v+p=M*j)
    (e low : ℤ) (me : ord x M=e) (ec : (e=0 ∧ low=0) ∨ e=1 ∧ (low=0 ∨ low=1))
    (q0 : 0≤ord x q) (pole : ord x j<0)
    (p1 : p=0 ∨ e-low≤ord x p)
    (rows : v≠0 → ord x v≤0 →
      (e-low≤2*ord x q+ord x v) ∧ (p=0 ∨ 3*(e-low)≤2*ord x p+ord x v)) :
    -ord x j≤ord x q+low ∧
      (-ord x j>low → p=0 ∨ -ord x j+e-2*low≤ord x p) := by
  by_cases simple : -ord x j≤low
  · exact ⟨by omega,fun z => (not_lt_of_ge simple z).elim⟩
  have d : p=0 ∨ ord x M+ord x j<ord x p := p1.imp_right (by rw [me]; omega)
  obtain ⟨vn,vo⟩ := polar_line_order x qn Mn jn line d
  rw [me] at vo
  have nonpos : ord x v≤0 := by
    rcases ec with z|⟨z,c⟩
    · omega
    · rcases c with z|z <;> omega
  obtain ⟨qv,pv⟩ := rows vn nonpos
  have qbound : -ord x j≤ord x q+low := by omega
  exact ⟨qbound,fun _ => pv.imp_right (by omega)⟩

theorem flat_odd_order_nonnegative (x : F) {f O : E} (fn : f≠0) (On : O≠0)
    (fD : rationalDerivative f=O^2) (flat : rationalDerivative O=0)
    (lower : -1≤ord x f) : 0≤ord x O := by
  have h := rational_derivative_lower_of_bound x fn (fD.symm ▸ pow_ne_zero _ On) (-1) lower
  rw [fD,ord_pow x On] at h
  change -1-(-1:ℤ)%2≤2*ord x O at h
  by_contra! pole
  have oe : ord x O= -1 := by omega
  have ordOdd : ord x O%2=1 := by rw [oe]; decide
  exact (rational_derivative_odd_order x On ordOdd).1 flat

theorem flat_odd_order_two (x : F) {f O : E} (fn : f≠0) (On : O≠0)
    (fD : rationalDerivative f=O^2) (flat : rationalDerivative O=0)
    (lower : 2≤ord x f) : 2≤ord x O := by
  have h := rational_derivative_lower_of_bound x fn (fD.symm ▸ pow_ne_zero _ On) 2 lower
  rw [fD,ord_pow x On] at h
  change 2-(2:ℤ)%2≤2*ord x O at h
  by_contra! low
  have oe : ord x O=1 := by omega
  have ordOdd : ord x O%2=1 := by rw [oe]; decide
  exact (rational_derivative_odd_order x On ordOdd).1 flat

private theorem square_polar_leading_order_two (x : F) {a q py M J V : E}
    (an : a≠0) (qn : q≠0) (jn : J≠0)
    (line : q*V+py=M*J) (flat : rationalDerivative (a*J/q)=0)
    (mdn : rationalDerivative M≠0) (mdUnit : ord x (rationalDerivative M)=0)
    (contact : rationalDerivative (a*V)=0 ∨ 2≤ord x (rationalDerivative (a*V)))
    (higher : py=0 ∨ ord x J<ord x py-1) :
    2≤ord x a+ord x J-ord x q := by
  let w := a*J/q
  have wn : w≠0 := div_ne_zero (mul_ne_zero an jn) qn
  have eq : a*V=a*py/q+M*w := by
    have rel : q*V=M*J+py := by rw [←line,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    unfold w
    rw [←mul_div_assoc M (a*J) q,←add_div,eq_div_iff qn]
    linear_combination a*rel
  have ed : rationalDerivative (a*V)=rationalDerivative (a*py/q)+rationalDerivative M*w := by
    rw [eq,rationalDerivative_add,rationalDerivative_mul,show rationalDerivative w=0 from flat,
      mul_zero,add_zero]
  have zon := mul_ne_zero mdn wn
  have zo : ord x (rationalDerivative M*w)=ord x a+ord x J-ord x q := by
    rw [ord_mul x mdn wn,mdUnit,zero_add]
    unfold w
    rw [ord_div x (mul_ne_zero an jn) qn,ord_mul x an jn]
  by_cases h : rationalDerivative (a*py/q)=0
  · rw [ed,h,zero_add] at contact
    simpa only [zo] using contact.resolve_left zon
  have pn : py≠0 := fun z => h (by rw [z,mul_zero,zero_div,general_derivative_zero])
  have d := rational_derivative_lower_order x (div_ne_zero (mul_ne_zero an pn) qn) h
  rw [ord_div x (mul_ne_zero an pn) qn,ord_mul x an pn] at d
  have strict : ord x (rationalDerivative M*w)<ord x (rationalDerivative (a*py/q)) := by
    have hp := higher.resolve_left pn
    omega
  obtain ⟨nz,ordEq⟩ := ord_add_of_lt x zon h strict
  rw [add_comm,←ed] at nz ordEq
  have hc := contact.resolve_left nz
  omega

theorem flat_wronskian_pole_charge_three (x : F) {a b q p M j v f O ratio lam : E}
    (an : a≠0) (bn : b≠0) (qn : q≠0) (Mn : M≠0) (jn : j≠0) (On : O≠0) (ln : lam≠0)
    (line : q*v+p=M*j) (ab : a*b=M*f) (fh : rationalDerivative f=O^2)
    (flatJ : rationalDerivative (j/a)=0) (flatA : rationalDerivative (a*j/q)=0)
    (flatQ : rationalDerivative q=0)
    (qRatio : q=O*ratio^2) (fRatio : lam*f=O^2*(M+ratio^4))
    (Md : rationalDerivative M≠0) (Md0 : ord x (rationalDerivative M)=0) (lam0 : ord x lam=0)
    (me : ord x M=1) (b2 : 2≤ord x b) (jp : ord x j<0)
    (θb : -ord x j≤ord x q)
    (ca : rationalDerivative (a*v)=0 ∨ 2≤ord x (rationalDerivative (a*v)))
    (cb : rationalDerivative (b*v)=0 ∨ 4≤ord x (rationalDerivative (b*v)))
    (pOrd : p=0 ∨ -ord x j+1≤ord x p) :
    2*(-ord x j)+2≤ord x O := by
  let σ := -ord x j
  have strict : p=0 ∨ ord x j<ord x p-1 := pOrd.imp_right (by omega)
  have alpha := square_polar_leading_order_two x an qn jn line flatA Md Md0 ca strict
  have b := flat_middle_order x an bn qn Mn jn On line ab fh flatJ flatQ (σ+1) 4 cb pOrd
  rw [me] at b
  let b₁ := 4-2-ord x j+ord x a+ord x q
  let b₂ := ord x f+(σ+1)-1-ord x j-1
  change min b₁ b₂≤2*ord x O at b
  have fn : f≠0 := fun z => mul_ne_zero an bn (by rw [ab,z,mul_zero])
  have cmp := congrArg (ord x) ab
  rw [ord_mul x an bn,ord_mul x Mn fn,me] at cmp
  have fo := ratio_controls_coefficient_order x qn On Mn ln qRatio fRatio fn (by omega) lam0
  rcases le_total b₁ b₂ with h|h
  · rw [min_eq_left h] at b
    unfold b₁ at b
    omega
  · rw [min_eq_right h] at b
    unfold b₂ at b
    by_cases L0 : 0≤ord x ratio
    · have z := fo.1 L0
      unfold σ at b
      omega
    · have z := fo.2 (lt_of_not_ge L0)
      unfold σ at b
      omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceFlatWronskianLocal6407

-- Source unit NativePlaceFlatWronskianRatio6407.lean
section UnitOfNativePlaceFlatWronskianRatio6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 1900000

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

/-- The actual flat Wronskian and its flat product with the odd part
give the ratio and the flat odd part in the native fraction field. -/
theorem native_flat_wronskian_ratio {D : KerD45Data} (q : K[X])
    (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (On : rationalOdd (nativeBetaCoefficient D)≠0)
    (qFlat : q.derivative=0) (productFlat : nativeDifferentiatedProduct D q=0) (qn : q≠0) :
    let f := nativeBetaCoefficient D
    let O := rationalOdd f
    ∃ L : E, planeMap q=O*L^2 ∧
      planeMap (C (Ndom.coeff 1))*f=O^2*(planeMap Ndom+L^4) ∧
      rationalDerivative O=0 := by
  let f := nativeBetaCoefficient D
  let O := rationalOdd f
  have pq : rationalDerivative (planeMap q*O)=0 := productFlat
  obtain ⟨h,hv⟩ := (rational_derivative_eq_zero_iff_square (planeMap q*O)).mp pq
  let L := h/O
  have Lr : planeMap q=O*L^2 := by
    unfold L
    have On' : O≠0 := On
    rw [div_pow,←mul_div_assoc,←hv,eq_div_iff (pow_ne_zero _ On')]
    ring
  have fr : planeMap (C (Ndom.coeff 1))*f=O^2*(planeMap Ndom+L^4) := by
    have e := native_general_q_squared q q2
    change (planeMap q)^2=planeMap (C (Ndom.coeff 1))*f+planeMap Ndom*O^2 at e
    rw [Lr,mul_pow,←pow_mul] at e
    linear_combination -e-(planeMap Ndom*O^2)*CharTwo.two_eq_zero (R:=E)
  have qN : planeMap q≠0 := fun z => qn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
  have oflat : rationalDerivative O=0 := by
    rw [rationalDerivative_mul,rationalDerivative_algebraMap,qFlat,map_zero,zero_mul,zero_add] at pq
    exact (mul_eq_zero.mp pq).resolve_left qN
  exact ⟨L,Lr,fr,oflat⟩


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceFlatWronskianRatio6407

-- Source unit LowTangentJets6407.lean
section UnitOfLowTangentJets6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407LowTangent

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401ContactKerD B6401QuotInterp B6401KerDOrders B6402HardFactor B6402MixedDegree
open B6401ListAndMCA (evalZBiPoly)
open B6407OffPlaneTangent B6407Prefix B6407NativeLabelAssembly
open P64LineOrder
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def seedJet (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (k j a : ℕ) :
    K[X] := ((lineShift (F.coeff k) x y).coeff j).coeff a

theorem seedJet_degree (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (q H k j a : ℕ)
    (hf : mixed q F≤H) (hy : y.natDegree≤q) :
    (seedJet F x y k j a).natDegree≤H := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n nn
  by_contra nz
  have slice : P64Found.WtLE 0 q 1 H (F.coeff k) := by
    intro a b l hc
    let p := ((F.coeff k).coeff b).coeff a
    have ne : p.coeff l≠0 := hc
    have low := le_natDegree_of_ne_zero ne
    have hi := (mixed_le_iff q H F).mp hf k b a (fun e : p=0 => ne (by rw [e,coeff_zero]))
    change p.natDegree+q*(b+k)≤H at hi
    simp only [zero_mul,zero_add,one_mul]
    rw [Nat.mul_add] at hi
    omega
  have cap := P64C6Weights.lineShift_weight (F.coeff k) x y q H slice hy a j n nz
  simp only [zero_mul,zero_add,one_mul] at cap
  omega

theorem seedJet_specialize (F : ContactPoly (Polynomial K)) (x : K) (y : K[X])
    (z : K) (k j a : ℕ) :
    (seedJet F x y k j a).eval z=
      ((shiftBi x (y.eval z) (evalZBiPoly (F.coeff k) z)).coeff j).coeff a := by
  rw [←seed_line_shift]
  simp only [evalZBiPoly,Polynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coe_evalRingHom,seedJet]

noncomputable def tangentAt (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (m : ℕ) :
    K[X][X] := initial (lineShift (F.coeff 0) x y) m+X*initial (lineShift (F.coeff 1) x y) m

theorem tangentAt_specialize (F : ContactPoly (Polynomial K)) (x : K) (y : K[X])
    (z : K) (m : ℕ) :
    (tangentAt F x y m).map (evalRingHom z)=
      initial (shiftBi x (y.eval z) (evalZBiPoly (F.coeff 0) z)) m+
      X*initial (shiftBi x (y.eval z) (evalZBiPoly (F.coeff 1) z)) m := by
  unfold tangentAt
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,initial_map,initial_map]
  change initial (evalZBiPoly (lineShift _ x y) z) m+X*initial (evalZBiPoly (lineShift _ x y) z) m=_
  rw [seed_line_shift,seed_line_shift]

theorem tangentAt_box (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (q H m : ℕ)
    (hf : mixed q F≤H) (hy : y.natDegree≤q) : B6407GradedTailBox.InBox (tangentAt F x y m) (m+1) H := by
  unfold tangentAt
  constructor
  · apply (natDegree_add_le _ _).trans
    exact max_le ((initial_degree _ _).trans (Nat.le_succ _))
      (natDegree_mul_le.trans (by rw [natDegree_X]; have := initial_degree (lineShift (F.coeff 1) x y) m; omega))
  · intro j
    rw [coeff_add]
    apply (natDegree_add_le _ _).trans
    have jet (k b : ℕ) : ((initial (lineShift (F.coeff k) x y) m).coeff b).natDegree≤H := by
      rw [initial_coeff]
      split_ifs
      · exact seedJet_degree F x y q H k b (m-b) hf hy
      · simp
    apply max_le (jet 0 j)
    cases j with
    | zero => simp
    | succ j => rw [coeff_X_mul]; exact jet 1 j

def LowerJetsStable {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) (z : K) : Prop :=
  ∀ i : I,∀ k j a : ℕ,k<2 → j+a<2 →
    (seedJet f.F (BinaryIRSProfile.domain i) (B6407HybridP64.linePow u₀ u₁ q i) k j a).eval z=0 →
    seedJet f.F (BinaryIRSProfile.domain i) (B6407HybridP64.linePow u₀ u₁ q i) k j a=0

private theorem drop_polynomials {J : Type} [Fintype J] (p : J→K[X]) (H : ℕ)
    (cap : ∀ j,(p j).natDegree≤H) :
    ∃ E : Finset K,E.card≤Fintype.card J*H ∧ ∀ z∉E,∀ j,(p j).eval z=0 → p j=0 := by
  classical
  let E := (Finset.univ : Finset J).biUnion fun ij => (p ij).roots.toFinset
  refine ⟨E,?_,?_⟩
  · calc
      E.card≤∑ ij : J,(p ij).roots.toFinset.card := Finset.card_biUnion_le
      _≤∑ _ij : J,H := Finset.sum_le_sum
        (fun j _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (cap j)))
      _=_ := by simp [nsmul_eq_mul]
  · intro z hz j root
    by_contra n
    apply hz
    apply Finset.mem_biUnion.mpr
    exact ⟨j,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots n).mpr root)⟩

/-- A clean seed preserves whether each of the six lower jet coefficients is
identically zero. The drop is taken before selecting the representative. -/
theorem stable_lower_jets {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q)
    (height : mixed q f.F≤106*q) :
    ∃ E : Finset K,E.card≤1400000000*q ∧ ∀ z∉E,LowerJetsStable f z := by
  classical
  let J := I × Fin 2 × Fin 3
  let p (ij : J) := seedJet f.F (BinaryIRSProfile.domain ij.1) (B6407HybridP64.linePow u₀ u₁ q ij.1)
    ij.2.1.val (if ij.2.2.val=2 then 1 else 0) (if ij.2.2.val=1 then 1 else 0)
  have degree (ij : J) : (p ij).natDegree≤106*q :=
    seedJet_degree f.F _ _ q _ _ _ _ height ((B6407HybridP64.linePow_natDegree_le u₀ u₁ q) _)
  obtain ⟨E,loss,prop⟩ := drop_polynomials p (106*q) degree
  refine ⟨E,?_,?_⟩
  · refine loss.trans ?_
    change Fintype.card (I × Fin 2 × Fin 3)*(106*q)≤1400000000*q
    simp only [Fintype.card_prod,Fintype.card_fin,BinaryLargeGap.index_card]
    omega
  · intro z hz i k j a hk ja eval
    have shape : (j=0 ∧ a=0) ∨ (j=0 ∧ a=1) ∨ (j=1 ∧ a=0) := by omega
    rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact prop z hz (i,⟨k,hk⟩,0) eval
    · exact prop z hz (i,⟨k,hk⟩,1) eval
    · exact prop z hz (i,⟨k,hk⟩,2) eval

end ProximityPrize.SubmissionBinaryLower.B6407LowTangent
end UnitOfLowTangentJets6407

-- Source unit GradedShearPieces6407.lean
section UnitOfGradedShearPieces6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6407HomogeneousShear B6402MixedDegree
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
local notation (priority := high) "X" => Polynomial.X
local notation "PP" R => Polynomial (Polynomial R)

section General
variable {R F : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field F] [CharP F 2] [Algebra R F] [IsFractionRing R F]

theorem shift_piece {P : PP R} (r : F) (e T : ℕ) (le : e≤T)
    (support : ∀ k j,k+j>T → (P.coeff k).coeff j=0) :
    shift r (baseChange (F:=F) (piece e P))=piece e (shift r (baseChange (F:=F) P)) := by
  conv_rhs => rw [←piece_sum P T support]
  rw [map_sum,map_sum,piece_map_sum]
  rw [Finset.sum_eq_single e]
  · exact (piece_of_homogeneous (homogeneous_shift
      (homogeneous_baseChange (piece_homogeneous e P)) r)).symm
  · intro d _ ne
    rw [piece_homogeneous_eq (homogeneous_shift (homogeneous_baseChange (piece_homogeneous d P)) r),
      if_neg (Ne.symm ne)]
  · exact fun hn => False.elim (hn (Finset.mem_range.mpr (by omega)))

theorem sheared_piece_cap {P : PP R} (r : F) (J e T : ℕ) (le : e≤T)
    (support : ∀ k j,k+j>T → (P.coeff k).coeff j=0)
    (cap : ∀ k,((shift r (baseChange (F:=F) P)).coeff k).natDegree≤J) :
    ∀ k,((shift r (baseChange (F:=F) (piece e P))).coeff k).natDegree≤J := by
  rw [shift_piece r e T le support]
  intro k
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [piece_coeff,coeff_eq_zero_of_natDegree_lt ((cap k).trans_lt hj)]
  simp


end General

section Native
variable {K : Type*} [Field K] [CharP K 2]
local notation "CP" => ContactPoly (Polynomial K)
local notation "R" => Polynomial (Polynomial K)

theorem piece_mixed (q : ℕ) (P : CP) (d : ℕ) : mixed q (piece d P)≤mixed q P := by
  apply (mixed_le_iff _ _ _).mpr
  intro k j i ne
  rw [piece_coeff]
  rw [piece_coeff] at ne
  split_ifs at ne ⊢ with h
  · exact (mixed_le_iff _ _ _).mp le_rfl k j i ne
  · simp at ne

/-- A nonzero homogeneous part of a sheared invariant factors into the
specified power of the line and an invariant of the smaller native bounds. -/
theorem graded_piece_quotient {a : R} (an : a≠0) (ab : (line a a.derivative).IsPrimitive)
    {P : CP} (d J w W s q T : ℕ) (hw : 1≤w) (H : Homogeneous d P)
    (ne : P≠0) (inv : contactDeriv P=0) (wt : wdeg w P≤W) (sl : P.natDegree≤s) (md : mixed q P≤T)
    (cap : ∀ k,((shift (algebraMap R (FractionRing R) a.derivative /
      algebraMap R (FractionRing R) a) (baseChange (F:=FractionRing R) P)).coeff k).natDegree≤J) :
    ∃ Q : CP, Homogeneous (d-(d-J)) Q ∧ contactDeriv Q=0 ∧
      Q.natDegree≤s-(d-J) ∧ wdeg w Q≤W-(d-J)*(w-1+a.natDegree) ∧
      (d-J)*(w-1+a.natDegree)≤W ∧ d-J≤s ∧
      mixed q Q≤T-(d-J)*(q+seedDegree a) ∧ (d-J)*(q+seedDegree a)≤T ∧
      P=nativeLinear a a.derivative^(d-J)*Q := by
  obtain ⟨Q,hQ,e⟩ := primitive_homogeneous_factor an ab d J H cap
  have Ln : nativeLinear a a.derivative≠0 := by
    intro z
    have h := linear_slope (b:=a.derivative) an
    rw [z,natDegree_zero] at h
    contradiction
  have qn : Q≠0 := fun z => ne (by rw [e,z,mul_zero])
  have Ln' := pow_ne_zero (d-J) Ln
  have wi : wdeg w (nativeLinear a a.derivative^(d-J))=(d-J)*(w-1+a.natDegree) := by
    have eq (n : ℕ) : wdeg w (nativeLinear a a.derivative^n)=n*(w-1+a.natDegree) := by
      induction n with
      | zero =>
        simp only [pow_zero,zero_mul]
        apply Nat.eq_zero_of_le_zero
        apply (wdeg_le_iff _ _ _).mpr
        intro k j i h
        have kz : k=0 := by by_contra nk; simp [coeff_one,nk] at h
        subst k
        have jz : j=0 := by by_contra nj; simp [coeff_one,nj] at h
        subst j
        have iz : i=0 := by by_contra ni; simp [coeff_one,ni] at h
        simp [iz]
      | succ n ih =>
        rw [pow_succ,wdeg_mul w (pow_ne_zero _ Ln) Ln,ih,linear_weight w hw an,Nat.succ_mul]
    exact eq _
  have seedPow (n : ℕ) : mixed q (nativeLinear a a.derivative^n)=n*(q+seedDegree a) := by
    induction n with
    | zero =>
      simp only [pow_zero,zero_mul]
      apply Nat.eq_zero_of_le_zero
      apply (mixed_le_iff _ _ _).mpr
      intro k j i hz
      have kz : k=0 := by by_contra nk; simp [coeff_one,nk] at hz
      subst k
      have jz : j=0 := by by_contra nj; simp [coeff_one,nj] at hz
      subst j
      have iz : i=0 := by by_contra ni; simp [coeff_one,ni] at hz
      subst i
      simp
    | succ n ih => rw [pow_succ,mixed_mul q (pow_ne_zero _ Ln) Ln,ih,linear_mixed q an,Nat.succ_mul]
  rw [e,mixed_mul q Ln' qn,seedPow] at md
  rw [e,wdeg_mul w Ln' qn,wi] at wt
  rw [e,natDegree_mul Ln' qn,natDegree_pow,linear_slope an,mul_one] at sl
  have LI : contactDeriv (nativeLinear a a.derivative^(d-J))=0 := by
    exact contactDeriv_pow _ _ (linear_contact a)
  have qi : contactDeriv Q=0 := by
    rw [e,contactDeriv_mul,LI,zero_mul,zero_add] at inv
    exact (mul_eq_zero.mp inv).resolve_left Ln'
  exact ⟨Q,hQ,qi,by omega,by omega,by omega,by omega,by omega,by omega,e⟩


end Native
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end UnitOfGradedShearPieces6407

-- Source unit GradedShearDecompose6407.lean
section UnitOfGradedShearDecompose6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial B6401ContactKerD B6401QuotInterp B6407HomogeneousShear B6402MixedDegree
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
local notation "CP" K => ContactPoly (Polynomial K)
local notation "R" K => Polynomial (Polynomial K)
variable {K : Type*} [Field K] [CharP K 2]

theorem weighted_support (w W : ℕ) (hw : 1<w) {P : CP K} (wt : wdeg w P≤W) :
    ∀ k j,k+j>W → (P.coeff k).coeff j=0 := by
  intro k j gt
  apply Polynomial.ext
  intro i
  rw [coeff_zero]
  by_contra nz
  have deg := (wdeg_le_iff _ _ _).mp wt k j i nz
  have h1 := Nat.mul_le_mul_left k (show 1≤w-1 by omega)
  have h2 := Nat.mul_le_mul_left j (show 1≤w by omega)
  omega

theorem graded_decomposition {a : R K} (an : a≠0) (ab : (line a a.derivative).IsPrimitive)
    (w W s q T J : ℕ) (hw : 1<w) {P : CP K} (inv : contactDeriv P=0)
    (wt : wdeg w P≤W) (sl : P.natDegree≤s) (md : mixed q P≤T)
    (cap : (changedOrdinate (shearRatio a) P).natDegree≤J) :
    ∃ Q : ℕ→CP K,
      (∀ d≤W,Homogeneous (d-cut J d) (Q d) ∧ contactDeriv (Q d)=0 ∧
        (Q d).natDegree≤s-cut J d ∧ wdeg w (Q d)≤W-tax w a.natDegree J d ∧
        mixed q (Q d)≤T-cut J d*(q+seedDegree a) ∧
        (Q d≠0 → tax w a.natDegree J d≤W ∧ cut J d≤s ∧ cut J d*(q+seedDegree a)≤T) ∧
        piece d P=nativeLinear a a.derivative^(cut J d)*Q d) ∧
      (∑ d∈Finset.range (W+1),nativeLinear a a.derivative^(cut J d)*Q d)=P := by
  have support := weighted_support w W hw wt
  have each (d : ℕ) : ∃ Q : CP K, d≤W →
      Homogeneous (d-cut J d) Q ∧ contactDeriv Q=0 ∧
        Q.natDegree≤s-cut J d ∧ wdeg w Q≤W-tax w a.natDegree J d ∧
        mixed q Q≤T-cut J d*(q+seedDegree a) ∧
        (Q≠0 → tax w a.natDegree J d≤W ∧ cut J d≤s ∧ cut J d*(q+seedDegree a)≤T) ∧
        piece d P=nativeLinear a a.derivative^(cut J d)*Q := by
    by_cases dh : d≤W
    · by_cases hz : piece d P=0
      · refine ⟨0,fun _ => ⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
        · intro k j _
          simp
        · simp [contactDeriv]
        · simp
        · simp [wdeg]
        · apply (mixed_le_iff _ _ _).mpr
          intro k j i n
          simp at n
        · simp
        · simp [hz]
      have pi : contactDeriv (piece d P)=0 := by
        rw [piece_contact,inv]
        ext k j
        simp [piece_coeff]
      have jet := (changedOrdinate_cap _ _ _).mp cap
      obtain ⟨Q,hQ,qi,qs,qw,sw,ss,qt,st,e⟩ :=
        graded_piece_quotient an ab d J w W s q T hw.le
          (piece_homogeneous d P) hz pi ((piece_weight w P d).trans wt)
          ((piece_slope P d).trans sl) ((piece_mixed q P d).trans md)
          (sheared_piece_cap (shearRatio a) J d W dh support jet)
      exact ⟨Q,fun _ => ⟨hQ,qi,qs,qw,qt,fun _ => ⟨sw,ss,st⟩,e⟩⟩
    · exact ⟨0,fun h => (dh h).elim⟩
  choose Q props using each
  refine ⟨Q,props,?_⟩
  rw [←piece_sum P W support]
  apply Finset.sum_congr rfl
  intro d hd
  exact (props d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))).2.2.2.2.2.2.symm

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
end UnitOfGradedShearDecompose6407
