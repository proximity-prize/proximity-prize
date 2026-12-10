import ProximityPrize.SubmissionBinaryLower.NativePlaceFlatWronskianRatio6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceFlatWronskianLocal6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPolarMass6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
import ProximityPrize.SubmissionBinaryLower.HighThreeProfile6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4200
set_option Elab.async false

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn : planeMap Ndom≠0 := nz _ (fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega)

theorem native_flat_wronskian_place {D : KerD45Data} (S : KerD45Syzygy D)
    (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient D)≠0)
    (qFlat : q.derivative=0) (productFlat : nativeDifferentiatedProduct D q=0)
    (R T : E) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) (x : L) :
    let O := ext (rationalOdd (nativeBetaCoefficient D))
    let J := ext (nativePolarQuotient S p q)
    0≤ord x O ∧ 2*max 0 (-ord x J)≤ord x O+2*squarePolarAllowance D x := by
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let v := ext (planeValue S)
  let P := ext (planeMap p)
  let Q := ext (planeMap q)
  let M := ext (planeMap Ndom)
  let f := ext (nativeBetaCoefficient D)
  let O := ext (rationalOdd (nativeBetaCoefficient D))
  let J := ext (nativePolarQuotient S p q)
  let lam := ext (planeMap (C (Ndom.coeff 1)))
  let low := squarePolarAllowance D x
  obtain ⟨U,qR,fR,Od⟩ := native_flat_wronskian_ratio q q2 On qFlat productFlat qn
  let U₀ := ext U
  have aN : a≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have bN : b≠0 := (_root_.map_ne_zero ext).mpr (nz _ bn)
  have Qn : Q≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have mN : M≠0 := (_root_.map_ne_zero ext).mpr Mn
  have oN : O≠0 := (_root_.map_ne_zero ext).mpr On
  have ln : lam≠0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
  have l0 : ord x lam=0 := extended_constant_order x _
  have qRatio : Q=O*U₀^2 := by simpa only [Q,O,U₀,map_mul,map_pow] using congrArg ext qR
  have fRatio : lam*f=O^2*(M+U₀^4) := by simpa only [lam,f,O,M,U₀,map_mul,map_pow,map_add] using congrArg ext fR
  have oflat : rationalDerivative O=0 := by
    dsimp only [O]
    rw [rationalDerivative_extend,Od,map_zero]
  have qflat : rationalDerivative Q=0 := by
    dsimp only [Q]
    rw [rationalDerivative_extend,rationalDerivative_algebraMap,qFlat,map_zero,map_zero]
  have fq : f=a*b/M := by
    dsimp only [f,a,b,M,nativeBetaCoefficient]
    rw [map_div₀,map_mul,map_mul]
  have ab : a*b=M*f := by rw [fq,mul_comm M,div_mul_cancel₀ _ mN]
  have fn : f≠0 := fq.symm ▸ div_ne_zero (mul_ne_zero aN bN) mN
  have fD : rationalDerivative f=O^2 := by
    dsimp only [f,O]
    rw [rationalDerivative_extend]
    exact map_pow ext _ _
  have md : rationalDerivative M=lam := by
    dsimp only [M,lam]
    rw [rationalDerivative_extend,rationalDerivative_algebraMap,locator_structure.1]
  have mdN : rationalDerivative M≠0 := md.symm ▸ ln
  have md0 : ord x (rationalDerivative M)=0 := by rw [md]; exact l0
  have a0 : 0≤ord x a := by dsimp only [a]; rw [extended_polynomial_order]; positivity
  have b0 : 0≤ord x b := by dsimp only [b]; rw [extended_polynomial_order]; positivity
  have P0 : 0≤ord x P := by dsimp only [P]; rw [extended_polynomial_order]; positivity
  have Q0 : 0≤ord x Q := by dsimp only [Q]; rw [extended_polynomial_order]; positivity
  have Pv : 0≤ord x (P^2*v) := polynomial_product_regular S 2 0 p p2 x
  have Qv : 0≤ord x (Q^2*v) := polynomial_product_regular S 2 1 q q2 x
  have aD : rationalDerivative (a*v)=0 ∨ 0≤ord x (rationalDerivative (a*v)) :=
    Or.inr (coefficient_derivative_regular S 2 x)
  have bD : rationalDerivative (b*v)=0 ∨ 0≤ord x (rationalDerivative (b*v)) :=
    Or.inr (coefficient_derivative_regular S 1 x)
  have Mlim : ord x M≤1 := by
    change ord x (ext (planeMap Ndom))≤1
    by_cases site : ∃ i : I, x=jK (BinaryIRSProfile.domain i)
    · rw [square_polar_order_locator x site]
    · rw [square_polar_order_locator_exterior x site]
      exact zero_le_one
  have flo : -1≤ord x f := by
    rw [fq,ord_div x (mul_ne_zero aN bN) mN,ord_mul x aN bN]
    linarith only [Mlim,a0,b0]
  have o0 : 0≤ord x O := flat_odd_order_nonnegative x fn oN fD oflat flo
  refine ⟨o0,?_⟩
  change 2*max 0 (-ord x J)≤ord x O+2*low
  by_cases jp : ord x J<0
  swap
  · rw [max_eq_left (by omega),mul_zero]
    have nn : 0≤low := by unfold low squarePolarAllowance; split <;> omega
    linarith only [o0,nn]
  have jN : J≠0 := fun e => by rw [e,general_ord_zero] at jp; omega
  rw [max_eq_right (by linarith only [jp])]
  have line : Q*v+P=M*J := by
    have h : planeMap q*planeValue S+planeMap p=planeMap Ndom*nativePolarQuotient S p q := by
      unfold nativePolarQuotient
      rw [mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
    simpa only [Q,v,P,M,J,map_add,map_mul] using congrArg ext h
  obtain ⟨gamma,_,lin₀⟩ := native_normalized_plane_fourth S p q p2 q2 R T norm
  let g := ext (planeMap (C gamma))
  let w := ext R
  have lin : Q*v+P=M*a*(g*w)^2 := by
    simpa only [Q,v,P,M,a,g,w,map_add,map_mul,map_pow] using congrArg ext lin₀
  have jEq : J=a*(g*w)^2 := by
    apply mul_left_cancel₀ mN
    rw [←mul_assoc]
    exact line.symm.trans lin
  have jFlat : rationalDerivative (J/a)=0 := by
    rw [jEq,mul_comm a,mul_div_cancel_right₀ _ aN,rationalDerivative_square]
  have aFlat : rationalDerivative (a*J/Q)=0 := by
    rw [jEq,show a*(a*(g*w)^2)=(a*g*w)^2 by ring,
      rationalDerivative_div _ _ Qn,rationalDerivative_square,qflat,zero_mul,mul_zero,add_zero,zero_div]
  have rows {W Py : G} (e : ℤ) (me : ord x M=e)
      (ec : (e=0 ∧ low=0) ∨ e=1 ∧ (low=0 ∨ low=1))
      (lin : Q*W+Py=M*J) (p1 : Py=0 ∨ e-low≤ord x Py)
      (cl : rationalDerivative (a*W)=0 ∨ 0≤ord x (rationalDerivative (a*W)))
      (cb : rationalDerivative (b*W)=0 ∨ 2*(e-low)≤ord x (rationalDerivative (b*W)))
      (contact : W≠0 → ord x W≤0 →
        (e-low≤2*ord x Q+ord x W) ∧ (Py=0 ∨ 3*(e-low)≤2*ord x Py+ord x W)) :
      2*(-ord x J)≤ord x O+2*low := by
    obtain ⟨th,pm⟩ := flat_wronskian_contact_thresholds x Qn mN jN lin e low me ec Q0 jp p1 contact
    exact flat_wronskian_pole_charge (a:=a) (b:=b) (q:=Q) (p:=Py) (M:=M) (j:=J) (v:=W) (f:=f)
      (O:=O) (ratio:=U₀) (lam:=lam) x aN bN Qn mN jN oN ln lin ab fD jFlat aFlat qflat
      qRatio fRatio mdN md0 l0 e low me ec o0 jp th cl cb pm
  have off {e : ℤ} (me : ord x M=e) (z : low=e) (ec : (e=0 ∧ low=0) ∨ e=1 ∧ (low=0 ∨ low=1)) :
      2*(-ord x J)≤ord x O+2*low := by
    have py : P=0 ∨ e-low≤ord x P := Or.inr (by rw [z,sub_self]; exact P0)
    have bdc : rationalDerivative (b*v)=0 ∨ 2*(e-low)≤ord x (rationalDerivative (b*v)) := by
      rw [z,sub_self,mul_zero]
      exact bD
    have pc (vn : v≠0) (_ : ord x v≤0) :
        (e-low≤2*ord x Q+ord x v) ∧ (P=0 ∨ 3*(e-low)≤2*ord x P+ord x v) := by
      rw [z,sub_self,mul_zero]
      rw [ord_mul x (pow_ne_zero _ Qn) vn,ord_pow x Qn] at Qv
      refine ⟨Qv,?_⟩
      by_cases pn : P=0
      · exact Or.inl pn
      rw [ord_mul x (pow_ne_zero _ pn) vn,ord_pow x pn] at Pv
      exact Or.inr Pv
    exact rows e me ec line py aD bdc pc
  by_cases loc : ∃ i : I, x=jK (BinaryIRSProfile.domain i)
  · obtain ⟨i,ix⟩ := loc
    have me : ord x M=1 := square_polar_order_locator x ⟨i,ix⟩
    by_cases hi : 2≤D.k i
    · have lc : low=0 := by
        unfold low squarePolarAllowance
        apply if_neg
        intro hx
        obtain ⟨n,z,e⟩ := Finset.mem_map.mp hx
        change jK (BinaryIRSProfile.domain n)=x at e
        have ni := BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
        have bad := (Finset.mem_filter.mp z).2
        rw [ni] at bad
        omega
      let y := D.y i
      let Y₁ := ext (planeMap (C y))
      let V := ext (planeValue S+planeMap (C y))
      let P₁ := ext (planeMap (p+q*C y))
      have Ve : V=v+Y₁ := by simp only [V,v,Y₁,map_add]
      have Pe : P₁=P+Q*Y₁ := by simp only [P₁,P,Q,Y₁,map_add,map_mul]
      have Lin : Q*V+P₁=M*J := by
        have c := (translated_sums Q P 0 v Y₁).1
        rw [Ve,Pe,c]
        exact line
      have p1 : P₁=0 ∨ 1-low≤ord x P₁ := by
        rw [lc,sub_zero,ix]
        apply extended_order_at_least _ _ 1
        have c := (native_high_shifted_wronskian_orders i hi p q r p2 q2 r2).1
        exact c.imp (by intro z; rw [z,map_zero]) (by intro h; rw [ord_algebraMap]; exact_mod_cast h)
      obtain ⟨ac,bc⟩ := native_high_shifted_contacts S i (cap i)
      have ac' : rationalDerivative (a*V)=0 ∨ 0≤ord x (rationalDerivative (a*V)) := by
        unfold a V
        rw [←map_mul,rationalDerivative_extend,ix]
        exact extended_order_at_least _ _ 0 (ac.imp_right ((by positivity : (0:ℤ)≤↑(2*D.k i-4:ℕ)).trans ·))
      have bc' : rationalDerivative (b*V)=0 ∨ 2*(1-low)≤ord x (rationalDerivative (b*V)) := by
        unfold b V
        rw [lc,←map_mul,rationalDerivative_extend,ix]
        have two : (2:ℤ)≤↑(2*D.k i-2:ℕ) := by omega
        exact extended_order_at_least _ _ 2 (bc.imp_right (two.trans ·))
      obtain ⟨_,contact⟩ := shifted_mixture_of_extension S p q r qn bn p2 q2 r2 i hi (cap i) x ix
      refine rows 1 me (Or.inr ⟨rfl,Or.inl lc⟩) Lin p1 ac' bc' ?_
      intro n o
      rw [lc,sub_zero]
      exact ⟨(contact n o).2.1,(contact n o).1⟩
    · have lc : low=1 := by
        unfold low squarePolarAllowance
        apply if_pos
        exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
      exact off me lc (Or.inr ⟨rfl,Or.inr lc⟩)
  · have me := square_polar_order_locator_exterior x loc
    have lc : low=0 := by
      unfold low squarePolarAllowance
      apply if_neg
      intro hx
      obtain ⟨i,_,eq⟩ := Finset.mem_map.mp hx
      exact loc ⟨i,eq.symm⟩
    exact off me lc (Or.inl ⟨rfl,lc⟩)


theorem native_flat_wronskian_pole_budget {D : KerD45Data} (S : KerD45Syzygy D)
    (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient D)≠0)
    (qFlat : q.derivative=0) (productFlat : nativeDifferentiatedProduct D q=0)
    (R T : E) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) :
    let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
    0≤φ ∧ 2*(nativePolarDenDegree S p q:ℤ)≤φ+2*((D.n0+D.n1:ℕ):ℤ) := by
  let O := ext (rationalOdd (nativeBetaCoefficient D))
  let J := ext (nativePolarQuotient S p q)
  let A := (ratModel J).denom.roots.toFinset
  let B := (ratModel O).num.roots.toFinset
  let C₀ := (ratModel O).denom.roots.toFinset
  let U := A∪(B∪C₀)
  have val (x : L) := native_flat_wronskian_place S bn p q r qn p2 q2 r2 On qFlat productFlat R T norm cap x
  have row (x : L) (_ : x∈U) : 2*((-ord x J).toNat:ℤ)≤ord x O+2*squarePolarAllowance D x := by
    have h := (val x).2
    change 2*max 0 (-ord x J)≤ord x O+2*squarePolarAllowance D x at h
    omega
  have bound := Finset.sum_le_sum row
  have cA : (ratModel J).denom.roots.toFinset⊆U := Finset.subset_union_left
  have cB : (ratModel O).num.roots.toFinset⊆U := Finset.subset_union_left.trans Finset.subset_union_right
  have cC : (ratModel O).denom.roots.toFinset⊆U := Finset.subset_union_right.trans Finset.subset_union_right
  have os : (∑ x∈U,ord x O)=spatialDegree (rationalOdd (nativeBetaCoefficient D)) := by
    rw [sum_ord_eq_intDegree O U cB cC]
    exact spatialDegree_extend jK _ On
  rw [←Finset.mul_sum,←Nat.cast_sum,sum_neg_ord_eq_denom_degree J U cA,Finset.sum_add_distrib,
    ←Finset.mul_sum,os] at bound
  have lo := sum_allowance_le D U
  constructor
  · rw [←os]
    exact Finset.sum_nonneg (fun x _ => (val x).1)
  · change 2*((ratModel J).denom.natDegree:ℤ)≤_
    omega

private noncomputable def flatThreeSites (D : KerD45Data) : Finset L :=
  ((Finset.univ : Finset I).filter fun i => D.k i=3).map
    ⟨fun i => jK (BinaryIRSProfile.domain i),fun _ _ h => BinaryIRSProfile.domain.injective ((jK).injective h)⟩

private noncomputable def flatThreeCredit (D : KerD45Data) (x : L) : ℤ :=
  if x∈flatThreeSites D then 1 else 0

private theorem card_filter_iff {J : Type} [Fintype J] {p q : J → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ j, p j ↔ q j) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h j]

private theorem flatThreeSites_card (D : KerD45Data) (cap : ∀ i,D.k i≤3) :
    (flatThreeSites D).card=D.n3 := by
  unfold flatThreeSites KerD45Data.n3
  rw [Finset.card_map]
  exact card_filter_iff (fun i => by have h := cap i; omega)

theorem native_flat_wronskian_place_tight {D : KerD45Data} (S : KerD45Syzygy D)
    (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient D)≠0)
    (qFlat : q.derivative=0) (productFlat : nativeDifferentiatedProduct D q=0)
    (R T : E) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) (x : L) :
    let O := ext (rationalOdd (nativeBetaCoefficient D))
    let J := ext (nativePolarQuotient S p q)
    2*max 0 (-ord x J)+2*flatThreeCredit D x≤ord x O+2*squarePolarAllowance D x := by
  by_cases h3 : x∈flatThreeSites D
  swap
  · have h0 : flatThreeCredit D x=0 := by unfold flatThreeCredit; exact ite_eq_right h3
    dsimp only
    rw [h0,mul_zero,add_zero]
    exact (native_flat_wronskian_place S bn p q r qn p2 q2 r2 On qFlat productFlat R T norm cap x).2
  have h1 : flatThreeCredit D x=1 := by unfold flatThreeCredit; exact ite_eq_left h3
  dsimp only
  rw [h1,mul_one]
  obtain ⟨i,imem,ix'⟩ := Finset.mem_map.mp h3
  have ik3 : D.k i=3 := (Finset.mem_filter.mp imem).2
  have ix : x=jK (BinaryIRSProfile.domain i) := ix'.symm
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let v := ext (planeValue S)
  let P := ext (planeMap p)
  let Q := ext (planeMap q)
  let M := ext (planeMap Ndom)
  let f := ext (nativeBetaCoefficient D)
  let O := ext (rationalOdd (nativeBetaCoefficient D))
  let J := ext (nativePolarQuotient S p q)
  let lam := ext (planeMap (C (Ndom.coeff 1)))
  let low := squarePolarAllowance D x
  obtain ⟨U,qR,fR,Od⟩ := native_flat_wronskian_ratio q q2 On qFlat productFlat qn
  let U₀ := ext U
  have aN : a≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have bN : b≠0 := (_root_.map_ne_zero ext).mpr (nz _ bn)
  have Qn : Q≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have mN : M≠0 := (_root_.map_ne_zero ext).mpr Mn
  have oN : O≠0 := (_root_.map_ne_zero ext).mpr On
  have ln : lam≠0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
  have l0 : ord x lam=0 := extended_constant_order x _
  have qRatio : Q=O*U₀^2 := by simpa only [Q,O,U₀,map_mul,map_pow] using congrArg ext qR
  have fRatio : lam*f=O^2*(M+U₀^4) := by simpa only [lam,f,O,M,U₀,map_mul,map_pow,map_add] using congrArg ext fR
  have oflat : rationalDerivative O=0 := by dsimp only [O]; rw [rationalDerivative_extend,Od,map_zero]
  have qflat : rationalDerivative Q=0 := by
    dsimp only [Q]; rw [rationalDerivative_extend,rationalDerivative_algebraMap,qFlat,map_zero,map_zero]
  have fq : f=a*b/M := by dsimp only [f,a,b,M,nativeBetaCoefficient]; rw [map_div₀,map_mul,map_mul]
  have ab : a*b=M*f := by rw [fq,mul_comm M,div_mul_cancel₀ _ mN]
  have fn : f≠0 := fq.symm ▸ div_ne_zero (mul_ne_zero aN bN) mN
  have fD : rationalDerivative f=O^2 := by dsimp only [f,O]; rw [rationalDerivative_extend]; exact map_pow ext _ _
  have md : rationalDerivative M=lam := by
    dsimp only [M,lam]; rw [rationalDerivative_extend,rationalDerivative_algebraMap,locator_structure.1]
  have mdN : rationalDerivative M≠0 := md.symm ▸ ln
  have md0 : ord x (rationalDerivative M)=0 := by rw [md]; exact l0
  have a0 : 0≤ord x a := by dsimp only [a]; rw [extended_polynomial_order]; positivity
  have Q0 : 0≤ord x Q := by dsimp only [Q]; rw [extended_polynomial_order]; positivity
  have me : ord x M=1 := square_polar_order_locator x ⟨i,ix⟩
  have b3 : 3≤ord x b := by
    dsimp only [b]
    rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
    have hdvd := B6407HighThreeProfile.order_three_middle_dvd i ik3
    exact_mod_cast (le_rootMultiplicity_iff bn).mpr hdvd
  have flo2 : 2≤ord x f := by
    rw [fq,ord_div x (mul_ne_zero aN bN) mN,ord_mul x aN bN,me]
    omega
  have o2 : 2≤ord x O := flat_odd_order_two x fn oN fD oflat flo2
  have lc : low=0 := by
    unfold low squarePolarAllowance
    apply if_neg
    intro hx
    obtain ⟨n,z,e⟩ := Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain n)=x at e
    have ni := BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
    have bad := (Finset.mem_filter.mp z).2
    rw [ni,ik3] at bad
    omega
  change 2*max 0 (-ord x J)+2≤ord x O+2*low
  rw [lc,mul_zero,add_zero]
  by_cases jp : ord x J<0
  swap
  · rw [max_eq_left (by omega),mul_zero,zero_add]
    exact o2
  have jN : J≠0 := fun e => by rw [e,general_ord_zero] at jp; omega
  rw [max_eq_right (by omega)]
  have line : Q*v+P=M*J := by
    have h : planeMap q*planeValue S+planeMap p=planeMap Ndom*nativePolarQuotient S p q := by
      unfold nativePolarQuotient; rw [mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
    simpa only [Q,v,P,M,J,map_add,map_mul] using congrArg ext h
  obtain ⟨gamma,_,lin₀⟩ := native_normalized_plane_fourth S p q p2 q2 R T norm
  let g := ext (planeMap (C gamma))
  let w := ext R
  have lin : Q*v+P=M*a*(g*w)^2 := by
    simpa only [Q,v,P,M,a,g,w,map_add,map_mul,map_pow] using congrArg ext lin₀
  have jEq : J=a*(g*w)^2 := by apply mul_left_cancel₀ mN; rw [←mul_assoc]; exact line.symm.trans lin
  have jFlat : rationalDerivative (J/a)=0 := by
    rw [jEq,mul_comm a,mul_div_cancel_right₀ _ aN,rationalDerivative_square]
  have aFlat : rationalDerivative (a*J/Q)=0 := by
    rw [jEq,show a*(a*(g*w)^2)=(a*g*w)^2 by ring,
      rationalDerivative_div _ _ Qn,rationalDerivative_square,qflat,zero_mul,mul_zero,add_zero,zero_div]
  let y := D.y i
  let Y₁ := ext (planeMap (C y))
  let V := ext (planeValue S+planeMap (C y))
  let P₁ := ext (planeMap (p+q*C y))
  have Ve : V=v+Y₁ := by simp only [V,v,Y₁,map_add]
  have Pe : P₁=P+Q*Y₁ := by simp only [P₁,P,Q,Y₁,map_add,map_mul]
  have Lin : Q*V+P₁=M*J := by
    have c := (translated_sums Q P 0 v Y₁).1
    rw [Ve,Pe,c]; exact line
  have hi : 2≤D.k i := by omega
  have p1 : P₁=0 ∨ 1≤ord x P₁ := by
    rw [ix]
    apply extended_order_at_least _ _ 1
    have c := (native_high_shifted_wronskian_orders i hi p q r p2 q2 r2).1
    exact c.imp (by intro z; rw [z,map_zero]) (by intro h; rw [ord_algebraMap]; exact_mod_cast h)
  obtain ⟨ac,bc⟩ := native_high_shifted_contacts S i (cap i)
  have ac' : rationalDerivative (a*V)=0 ∨ 2≤ord x (rationalDerivative (a*V)) := by
    unfold a V
    rw [←map_mul,rationalDerivative_extend,ix]
    have two : (2:ℤ)≤↑(2*D.k i-4:ℕ) := by omega
    exact extended_order_at_least _ _ 2 (ac.imp_right (two.trans ·))
  have bc' : rationalDerivative (b*V)=0 ∨ 4≤ord x (rationalDerivative (b*V)) := by
    unfold b V
    rw [←map_mul,rationalDerivative_extend,ix]
    have four : (4:ℤ)≤↑(2*D.k i-2:ℕ) := by omega
    exact extended_order_at_least _ _ 4 (bc.imp_right (four.trans ·))
  obtain ⟨_,contact⟩ := shifted_mixture_of_extension S p q r qn bn p2 q2 r2 i hi (cap i) x ix
  have contact' (n : V≠0) (o : ord x V≤0) :
      (1-0≤2*ord x Q+ord x V) ∧ (P₁=0 ∨ 3*(1-0)≤2*ord x P₁+ord x V) := by
    simpa only [sub_zero,mul_one] using ⟨(contact n o).2.1,(contact n o).1⟩
  obtain ⟨th,pm⟩ := flat_wronskian_contact_thresholds x Qn mN jN Lin 1 0 me (Or.inr ⟨rfl,Or.inl rfl⟩)
    Q0 jp (by simpa only [sub_zero] using p1) contact'
  have pm' : P₁=0 ∨ -ord x J+1≤ord x P₁ := by
    have h := pm (by omega)
    simpa only [mul_zero,sub_zero] using h
  exact flat_wronskian_pole_charge_three (a:=a) (b:=b) (q:=Q) (p:=P₁) (M:=M) (j:=J) (v:=V) (f:=f)
    (O:=O) (ratio:=U₀) (lam:=lam) x aN bN Qn mN jN oN ln Lin ab fD jFlat aFlat qflat
    qRatio fRatio mdN md0 l0 me (by omega) jp (by simpa only [add_zero] using th) ac' bc' pm'

theorem native_flat_wronskian_pole_budget_tight {D : KerD45Data} (S : KerD45Syzygy D)
    (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient D)≠0)
    (qFlat : q.derivative=0) (productFlat : nativeDifferentiatedProduct D q=0)
    (R T : E) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) :
    let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
    0≤φ ∧ 2*(nativePolarDenDegree S p q:ℤ)+2*(D.n3:ℤ)≤φ+2*((D.n0+D.n1:ℕ):ℤ) := by
  let O := ext (rationalOdd (nativeBetaCoefficient D))
  let J := ext (nativePolarQuotient S p q)
  let A := (ratModel J).denom.roots.toFinset
  let B := (ratModel O).num.roots.toFinset
  let C₀ := (ratModel O).denom.roots.toFinset
  let U := (A∪(B∪C₀))∪flatThreeSites D
  have val (x : L) := native_flat_wronskian_place_tight S bn p q r qn p2 q2 r2 On qFlat productFlat R T norm cap x
  have row (x : L) (_ : x∈U) :
      2*((-ord x J).toNat:ℤ)+2*flatThreeCredit D x≤ord x O+2*squarePolarAllowance D x := by
    have h := val x
    change 2*max 0 (-ord x J)+2*flatThreeCredit D x≤ord x O+2*squarePolarAllowance D x at h
    omega
  have bound := Finset.sum_le_sum row
  have cA : (ratModel J).denom.roots.toFinset⊆U :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have cB : (ratModel O).num.roots.toFinset⊆U :=
    (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left
  have cC : (ratModel O).denom.roots.toFinset⊆U :=
    (Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left
  have cT : flatThreeSites D⊆U := Finset.subset_union_right
  have os : (∑ x∈U,ord x O)=spatialDegree (rationalOdd (nativeBetaCoefficient D)) := by
    rw [sum_ord_eq_intDegree O U cB cC]
    exact spatialDegree_extend jK _ On
  have ts : (∑ x∈U,flatThreeCredit D x)=(D.n3:ℤ) := by
    unfold flatThreeCredit
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr cT,flatThreeSites_card D cap]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Nat.cast_sum,
    sum_neg_ord_eq_denom_degree J U cA,ts,Finset.sum_add_distrib,←Finset.mul_sum,os] at bound
  have lo := sum_allowance_le D U
  refine ⟨(native_flat_wronskian_pole_budget S bn p q r qn p2 q2 r2 On qFlat productFlat R T norm cap).1,?_⟩
  change 2*((ratModel J).denom.natDegree:ℤ)+2*(D.n3:ℤ)≤_
  omega

theorem native_flat_wronskian_combined_budget {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0≠0) (bn : D.gj 1≠0) (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient D)≠0)
    (qFlat : q.derivative=0) (productFlat : nativeDifferentiatedProduct D q=0)
    (R T : E) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i≤3) (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774) :
    2097152+spatialDegree (rationalOdd (nativeBetaCoefficient D))+2*(D.n3:ℤ)≤
      2*spatialDegree (planeMap q*nativeShiftedQuotient S q r)+
      2*spatialDegree (nativeDeterminantValue p q r)+
      8*((D.n0+D.n1:ℕ):ℤ) := by
  let O := ext (rationalOdd (nativeBetaCoefficient D))
  let J := ext (nativePolarQuotient S p q)
  let k := ext (nativeDeterminantValue p q r)
  let U := ext (nativeShiftedQuotient S q r)
  let sup (u : G) : Finset L := (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
  let A := (sup k∪sup U)∪(sup O∪flatThreeSites D)
  have kN := native_determinant_nonzero S p q r p2 q2 r2
  have uN := native_shifted_quotient_nonzero S p0 q r q2 r2
  have row (x : L) (_ : x∈A) :
      2*flatThreeCredit D x-8*squarePolarAllowance D x≤2*ord x k+2*ord x U+ord x O := by
    have hcomp := (native_general_companion_places S p0 bn p q r qn p2 q2 r2 R T Tn norm cap x).1
    have hflat := native_flat_wronskian_place_tight S bn p q r qn p2 q2 r2 On qFlat productFlat R T norm cap x
    have ho0 := (native_flat_wronskian_place S bn p q r qn p2 q2 r2 On qFlat productFlat R T norm cap x).1
    change -4*squarePolarAllowance D x≤ord x k+max 0 (-ord x J)+ord x U at hcomp
    change 2*max 0 (-ord x J)+2*flatThreeCredit D x≤ord x O+2*squarePolarAllowance D x at hflat
    change 0≤ord x O at ho0
    by_cases hlow : x∈squarePolarLowNodes D
    · have hl1 : squarePolarAllowance D x=1 := by unfold squarePolarAllowance; exact if_pos hlow
      have h30 : flatThreeCredit D x=0 := by
        unfold flatThreeCredit
        apply if_neg
        intro h3
        obtain ⟨i,hi,ix⟩ := Finset.mem_map.mp h3
        obtain ⟨j,hj,jx⟩ := Finset.mem_map.mp hlow
        have ij := BinaryIRSProfile.domain.injective ((jK).injective (ix.trans jx.symm))
        have hki : D.k i=3 := (Finset.mem_filter.mp hi).2
        have hkj : D.k j<2 := (Finset.mem_filter.mp hj).2
        rw [ij] at hki
        omega
      by_cases jneg : ord x J<0
      · have hneg := native_general_companion_place_low_neg_J S p0 p q r qn p2 q2 r2 x hl1 jneg
        change -3≤ord x k+(-ord x J)+ord x U at hneg
        rw [hl1,h30] at hflat ⊢
        rw [max_eq_right (by omega)] at hflat
        omega
      · rw [hl1] at hcomp
        rw [hl1,h30]
        rw [max_eq_left (by omega)] at hcomp
        omega
    · have hl0 : squarePolarAllowance D x=0 := by unfold squarePolarAllowance; exact if_neg hlow
      rw [hl0] at hcomp hflat ⊢
      omega
  have bound := Finset.sum_le_sum row
  have cK : sup k⊆A := Finset.subset_union_left.trans Finset.subset_union_left
  have cU : sup U⊆A := Finset.subset_union_right.trans Finset.subset_union_left
  have cO : sup O⊆A := Finset.subset_union_left.trans Finset.subset_union_right
  have cT : flatThreeSites D⊆A := Finset.subset_union_right.trans Finset.subset_union_right
  have ks : (∑ x∈A,ord x k)=spatialDegree (nativeDeterminantValue p q r) := by
    rw [sum_ord_eq_intDegree k A (Finset.subset_union_left.trans cK) (Finset.subset_union_right.trans cK)]
    exact spatialDegree_extend jK _ kN
  have us : (∑ x∈A,ord x U)=spatialDegree (nativeShiftedQuotient S q r) := by
    rw [sum_ord_eq_intDegree U A (Finset.subset_union_left.trans cU) (Finset.subset_union_right.trans cU)]
    exact spatialDegree_extend jK _ uN
  have os : (∑ x∈A,ord x O)=spatialDegree (rationalOdd (nativeBetaCoefficient D)) := by
    rw [sum_ord_eq_intDegree O A (Finset.subset_union_left.trans cO) (Finset.subset_union_right.trans cO)]
    exact spatialDegree_extend jK _ On
  have ts : (∑ x∈A,flatThreeCredit D x)=(D.n3:ℤ) := by
    unfold flatThreeCredit
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr cT,flatThreeSites_card D cap]
  have lo := sum_allowance_le D A
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,ks,us,os,ts] at bound
  have eqU : spatialDegree (planeMap q*nativeShiftedQuotient S q r)=
      1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))+spatialDegree (nativeShiftedQuotient S q r) := by
    rw [spatialDegree_mul (nz _ qn) uN,spatialDegree_algebraMap,native_nonsquare_q_degree bn q qn q2 width On]
  omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
