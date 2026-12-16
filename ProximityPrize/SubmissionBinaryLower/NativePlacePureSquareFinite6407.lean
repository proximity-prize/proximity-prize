import ProximityPrize.SubmissionBinaryLower.NativePlaceOddDegree6407
import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareData6407
import ProximityPrize.SubmissionBinaryLower.NativePlacePureSquareOrders6407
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
