import ProximityPrize.SubmissionBinaryLower.NativePlaceSquareBranch6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceRationalContact6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceBetaPoleForms6407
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
