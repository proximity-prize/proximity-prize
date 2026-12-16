import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNativeBudgets6407
set_option Elab.async false

-- merged module NativePlaceBetaExteriorRows6407
section Merged_NativePlaceBetaExteriorRows6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]

local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E

structure BetaExteriorOrders (a H ρ τ yₙ θ γ m : ℤ) : Prop where
  leading_nonnegative : 0≤ a
  middle_nonnegative : 0≤ H
  numerator_nonnegative : 0≤τ
  source_order : 0≤ yₙ ∧ yₙ≤1
  source_unit_at_denominator_root : 0<τ → yₙ=0
  determinant_order : γ=a+2*ρ
  wronskian_order : 2*θ=a+H-yₙ+8*τ
  pole_nonnegative : 0≤ m
  determinant_regular : 0≤γ
  plane_pole : m≤2*γ
  middle_wronskian_contact : 5*m≤2*θ
  minimum_alternative : 2*τ-ρ≤ m ∨ 8*τ+H-a-yₙ-4*ρ≤2*m ∨ 8*τ≤ a+yₙ+4*ρ
  leading_parity : a< m → (a-m)%2=0
  middle_parity : H< m → (H-m)%2=0

def BetaExteriorPoleClass (a H ρ yₙ : ℤ) : Prop :=
  3*(-ρ)≤ a ∨ (yₙ=0 ∧ 20*(-ρ)≤7*a-3*H) ∨ (yₙ=1 ∧ 11*(-ρ)≤4*a)

def BetaExteriorPoleBound (a H ρ yₙ : ℤ) : Prop :=
  3*(-ρ)≤ a ∨ 20*(-ρ)+3*H-3*yₙ≤7*a

theorem BetaExteriorPoleBound.to_class {a H ρ yₙ : ℤ}
    (h : BetaExteriorPoleBound a H ρ yₙ) (hn : 0≤ H) (pole : ρ<0) (yBound : 0≤ yₙ ∧ yₙ≤1) :
    BetaExteriorPoleClass a H ρ yₙ := by
  rcases h with h|h
  · exact Or.inl h
  by_cases z : yₙ=0
  · exact Or.inr (Or.inl ⟨z,by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega,beta_pole_source_one_bound _ _ (by omega) (by omega)⟩)

theorem BetaExteriorOrders.simple_denominator_root {a H ρ yₙ θ γ m : ℤ}
    (B : BetaExteriorOrders a H ρ 1 yₙ θ γ m) : 2≤γ := by
  have an := B.leading_nonnegative
  have mn := B.middle_nonnegative
  have pol := B.plane_pole
  have g0 := B.determinant_regular
  have ge := B.determinant_order
  have sz := B.source_unit_at_denominator_root (by decide)
  have alt := B.minimum_alternative
  by_contra! small
  have possible : a=1 ∧ m=2 := by omega
  have parity := B.leading_parity (by omega)
  omega

theorem BetaExteriorOrders.level_zero_root_charge {a H ρ τ yₙ θ γ m : ℤ}
    (B : BetaExteriorOrders a H ρ τ yₙ θ γ m) (positive : 0<τ) :
    2*τ-γ≤4*(τ-1) := by
  by_cases h : τ=1
  · subst τ
    have := B.simple_denominator_root
    omega
  · have := B.determinant_regular
    omega


/-- The unforced exterior inequalities from actual translated polynomials,
their rational plane, and regular differentiated rows. -/
theorem exterior_beta_orders_of_regular_rows (x : F) (A B C P Q R : F[X])
    (V W rootK third : E) (ρ τ yₙ : ℤ)
    (an : A≠0) (bn : B≠0) (cn : C≠0) (pn : P≠0) (qn : Q≠0) (rn : R≠0)
    (vn : V≠0) (wn : W≠0) (kn : rootK≠0) (tn : third≠0)
    (m0 : ord x V≤0) (Wunit : ord x W=0)
    (τn : 0≤τ) (yBound : 0≤ yₙ ∧ yₙ≤1) (yu : 0<τ → yₙ=0)
    (kShape : ord x rootK=(A.rootMultiplicity x : ℤ)+2*ρ)
    (qShape : 2*(Q.rootMultiplicity x : ℤ)=(A.rootMultiplicity x : ℤ)+B.rootMultiplicity x-yₙ+8*τ)
    (qV : ι Q*V+ι P=W*rootK) (rV : ι R=ι Q*V^2)
    (cForm : ι C=ι A*V^4+ι B*V^2+third)
    (thirdOrd : ord x third=(A.rootMultiplicity x : ℤ)+yₙ+4*ρ-8*τ)
    (pContact : 0≤ ord x ((ι P)^2*V)) (rContact : 0≤ ord x ((ι R)^2*V))
    (Areg : rationalDerivative (ι A*V)=0 ∨ 0≤ ord x (rationalDerivative (ι A*V)))
    (Breg : rationalDerivative (ι B*V)=0 ∨ 0≤ ord x (rationalDerivative (ι B*V))) :
    BetaExteriorOrders (A.rootMultiplicity x) (B.rootMultiplicity x) ρ τ yₙ
      (Q.rootMultiplicity x) (ord x rootK) (-ord x V) := by
  let a := (A.rootMultiplicity x : ℤ)
  let H := (B.rootMultiplicity x : ℤ)
  let θ := (Q.rootMultiplicity x : ℤ)
  let γ := ord x rootK
  let m := -ord x V
  have nz (p : F[X]) (n : p≠0) : ι p≠0 := fun z => n
    ((IsFractionRing.injective F[X] E) (by simpa using z))
  have hm : 0≤ m := by dsimp only [m]; omega
  have θr := congrArg (ord x) rV
  rw [ord_algebraMap,ord_mul _ (nz _ qn) (pow_ne_zero 2 vn),ord_pow _ vn,ord_algebraMap] at θr
  rw [ord_mul _ (pow_ne_zero 2 (nz _ pn)) vn,ord_pow _ (nz _ pn),ord_algebraMap] at pContact
  rw [ord_mul _ (pow_ne_zero 2 (nz _ rn)) vn,ord_pow _ (nz _ rn),ord_algebraMap] at rContact
  have f3 : 5*m≤2*θ := by dsimp only [m,θ]; omega
  have tri := (ord_triangle_of_add x (mul_ne_zero (nz _ qn) vn) (nz _ pn) (mul_ne_zero wn kn) qV).1
  rw [ord_mul _ (nz _ qn) vn,ord_mul _ wn kn,Wunit,ord_algebraMap,ord_algebraMap,zero_add] at tri
  have f2 : m≤2*γ := by dsimp only [m,γ,θ] at f3 ⊢; omega
  have gamma0 : 0≤γ := by omega
  let T₁ := ι A*V^4
  let T₂ := ι B*V^2
  have n₁ : T₁≠0 := mul_ne_zero (nz _ an) (pow_ne_zero 4 vn)
  have n₂ : T₂≠0 := mul_ne_zero (nz _ bn) (pow_ne_zero 2 vn)
  have or1 : ord x T₁=a-4*m := by
    unfold T₁
    rw [ord_mul _ (nz _ an) (pow_ne_zero 4 vn),ord_pow _ vn,ord_algebraMap]
    dsimp only [a,m]
    ring
  have or2 : ord x T₂=H-2*m := by
    unfold T₂
    rw [ord_mul _ (nz _ bn) (pow_ne_zero 2 vn),ord_pow _ vn,ord_algebraMap]
    dsimp only [H,m]
    ring
  have or3 : ord x third=a+yₙ+4*ρ-8*τ := thirdOrd
  have f4 : 2*τ-ρ≤ m ∨ 8*τ+H-a-yₙ-4*ρ≤2*m ∨ 8*τ≤ a+yₙ+4*ρ := by
    by_contra! fail
    have t1 : ord x third< ord x T₁ := by rw [or1,or3]; omega
    have t2 : ord x third< ord x T₂ := by rw [or2,or3]; omega
    have d : ord x (ι C)=ord x third := by
      change ι C=T₁+T₂+third at cForm
      rw [cForm,show T₁+T₂+third=third+T₁+T₂ by ring,ord_sum_three_unique_least x tn n₁ n₂ t1 t2]
    rw [ord_algebraMap,or3] at d
    omega
  have parity (p : F[X]) (pn : p≠0)
      (reg : rationalDerivative (ι p*V)=0 ∨ 0≤ ord x (rationalDerivative (ι p*V))) :
      (p.rootMultiplicity x : ℤ)< m → ((p.rootMultiplicity x : ℤ)-m)%2=0 := by
    intro low
    by_contra! bad
    have odd : ((p.rootMultiplicity x : ℤ)-m)%2=1 := by omega
    have po := ord_mul x (nz _ pn) vn
    rw [ord_algebraMap] at po
    have eq : ord x (ι p*V)=(p.rootMultiplicity x : ℤ)-m := by rw [po]; unfold m; ring
    have v := rational_derivative_odd_order x (mul_ne_zero (nz _ pn) vn) (by rw [eq]; exact odd)
    rcases reg with h|h
    · exact v.1 h
    · rw [v.2,eq] at h
      omega
  exact ⟨Int.natCast_nonneg _,Int.natCast_nonneg _,τn,yBound,yu,kShape,qShape,hm,gamma0,f2,f3,f4,
    parity A an Areg,parity B bn Breg⟩

omit [PerfectRing F 2] in
theorem exists_exterior_flat_lift (x : F) (a b c p q r v : E) (an : a≠0) (qn : q≠0) :
    ∃ liftY : F[X], liftY.derivative=0 ∧ v+ι liftY≠0 ∧ ord x (v+ι liftY)≤0 ∧
      a*(ι liftY)^4+b*(ι liftY)^2+c≠0 ∧ p+q*ι liftY≠0 ∧ r+q*(ι liftY)^2≠0 := by
  have existsBase : ∃ y : F, v+ι (C y)≠0 ∧ ord x (v+ι (C y))≤0 := by
    by_cases vn : v=0
    · refine ⟨1,?_⟩
      simp [vn]
    by_cases pos : 0< ord x v
    · have ord : ord x (1:E)< ord x v := by simpa using pos
      have h := ord_add_of_lt x (one_ne_zero : (1:E)≠0) vn ord
      refine ⟨1,?_,?_⟩
      · simpa only [map_one,C_1,add_comm] using h.1
      · rw [C_1,map_one,add_comm,h.2,ord_one]
    · refine ⟨0,?_⟩
      exact ⟨by simpa using vn,by simpa using le_of_not_gt pos⟩
  obtain ⟨y,vn,vo⟩ := existsBase
  obtain ⟨liftY,dy,jets,vs,co,pp,rr⟩ := exists_flat_quartic_lift x y a b c p q r v an qn
  refine ⟨liftY,dy,vs,?_,co,pp,rr⟩
  have eq : v+ι liftY=(v+ι (C y))+ι (liftY-C y) := by rw [map_sub]; ring
  by_cases dn : liftY-C y=0
  · simpa [eq,dn] using vo
  have dn' : ι (liftY-C y)≠0 := fun z => dn ((IsFractionRing.injective F[X] E) (by simpa using z))
  have mul := (le_rootMultiplicity_iff dn).mpr jets
  have lt : ord x (v+ι (C y))< ord x (ι (liftY-C y)) := by
    rw [ord_algebraMap]
    omega
  rw [eq,(ord_add_of_lt x vn dn' lt).2]
  exact vo

section Native

open B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorNative B6407ExteriorHasse
open B6407TerminalResultant B6401Params ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "Lx" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "J" => (algebraMap L[X] Lx)

/-- The basic unforced exterior type rows on the true base-changed beta
source. The lift can be chosen regular with a nonnegative plane pole order. -/
theorem native_beta_exterior_orders_and_pole_bounds {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (data : NativeFlatBetaData S p q r) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) (x : L)
    (outside : ∀ i : BinaryIRSProfile.Index, jK (BinaryIRSProfile.domain i)≠x) :
    ∃ liftY : L[X], liftY.derivative=0 ∧
      BetaExteriorOrders (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
        (ord x (extend jK data.R)) ((data.d.map jK).rootMultiplicity x)
        ((data.source.map jK).rootMultiplicity x) ((q.map jK).rootMultiplicity x)
        (ord x (extend jK data.rootK)) (-ord x (extend jK (planeValue S)+J liftY)) ∧
      (((data.d.map jK).rootMultiplicity x)=0 → ord x (extend jK data.R)<0 →
        BetaExteriorPoleBound (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
          (ord x (extend jK data.R)) ((data.source.map jK).rootMultiplicity x)) := by
  let A := (D.gj 2).map jK
  let B := (D.gj 1).map jK
  let C0 := (D.gj 0).map jK
  let P := p.map jK
  let Q := q.map jK
  let R := r.map jK
  let M := Ndom.map jK
  let d := data.d.map jK
  let e := data.e.map jK
  let src := data.source.map jK
  let δ0 := S.p.comp (X^2)
  let δ := δ0.map jK
  let v := extend jK (planeValue S)
  let rho := extend jK data.R
  let kRoot := extend jK data.rootK
  have jn (u : L[X]) (hn : u≠0) : J u≠0 :=
    fun z => hn ((IsFractionRing.injective L[X] Lx) (by simpa using z))
  have mne (u : K[X]) (hn : u≠0) : u.map jK≠0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr hn
  have an : A≠0 := mne _ D.g2_ne_zero
  have bn' : B≠0 := mne _ bn
  have qn' : Q≠0 := mne _ qn
  have dn : d≠0 := mne _ data.d_ne
  have en : e≠0 := mne _ data.e_ne
  have δn : δ≠0 := mne _ (fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z))
  have δflat : δ.derivative=0 := by
    unfold δ δ0
    rw [derivative_map,derivative_comp_square,Polynomial.map_zero]
  have mu : M.eval x≠0 := map_locator_at x outside
  have mn : M≠0 := fun z => mu (by simp [z])
  have mord : ord x (J M)=0 := by rw [ord_algebraMap,rootMultiplicity_eq_zero mu,Nat.cast_zero]
  have rn : rho≠0 := (_root_.map_ne_zero (extend jK)).mpr data.R_ne
  have kn : kRoot≠0 := (_root_.map_ne_zero (extend jK)).mpr data.rootK_ne
  obtain ⟨liftY,flat,vn,vo,cn,pn,rn'⟩ := exists_exterior_flat_lift x (J A) (J B) (J C0) (J P)
    (J Q) (J R) v (jn _ an) (jn _ qn')
  let V := v+J liftY
  change V≠0 at vn
  let U := S.R.map jK+δ*liftY
  let h := A*liftY^4+B*liftY^2+C0
  let p' := P+Q*liftY
  let r' := R+Q*liftY^2
  have hn : h≠0 := fun z => cn (by simpa only [h,map_add,map_mul,map_pow,map_zero] using congrArg J z)
  have pN : p'≠0 := fun z => pn (by simpa only [p',map_add,map_mul,map_zero] using congrArg J z)
  have rN : r'≠0 := fun z => rn' (by simpa only [r',map_add,map_mul,map_pow,map_zero] using congrArg J z)
  have Vq : V=J U/J δ := by
    have := jn _ δn
    unfold V v planeValue U
    simp only [map_div₀,extend_algebraMap,map_add,map_mul]
    change J (S.R.map jK)/J δ+J liftY=(J (S.R.map jK)+J δ*J liftY)/J δ
    field_simp
  have un : U≠0 := fun z => vn (by rw [Vq,z,map_zero,zero_div])
  have pd : P^2=(A*C0).derivative := by
    simpa only [P,A,C0,Polynomial.map_pow,Polynomial.map_mul,← derivative_map] using congrArg (Polynomial.map jK) p2
  have qd : Q^2=(A*B).derivative := by
    simpa only [Q,A,B,Polynomial.map_pow,Polynomial.map_mul,← derivative_map] using congrArg (Polynomial.map jK) q2
  have rd : R^2=(B*C0).derivative := by
    simpa only [R,B,C0,Polynomial.map_pow,Polynomial.map_mul,← derivative_map] using congrArg (Polynomial.map jK) r2
  obtain ⟨pS,rS⟩ := shifted_wronskian_squares A B C0 P Q R liftY pd qd rd
  let gj (j : Fin 3) := (D.gj j).map jK
  have row (j : Fin 3) : δ∣(gj j*U).derivative := by
    have native := congrArg (Polynomial.map jK) (syzygy_derivative S j)
    simp only [Polynomial.map_mul,← derivative_map] at native
    change (gj j*S.R.map jK).derivative=δ*_ at native
    unfold U
    rw [mul_add,derivative_add,native,derivative_mul,derivative_mul,δflat,flat]
    simp only [zero_mul,mul_zero,add_zero]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have hrow : δ∣(h*U).derivative := by
    have expr : h*U=(A*U)*liftY^4+(B*U)*liftY^2+C0*U := by unfold h; ring
    rw [expr,derivative_add,derivative_add,derivative_mul (f:=A*U),derivative_mul (f:=B*U),
      derivative_fourth,derivative_square,mul_zero,mul_zero,add_zero,add_zero]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (row 2) _) (dvd_mul_of_dvd_left (row 1) _)) (row 0)
  have aReg : rationalDerivative (J A*V)=0 ∨ 0≤ ord x (rationalDerivative (J A*V)) := by
    rw [Vq,← mul_div_assoc,← map_mul]
    exact rational_derivative_contact_of_dvd x (A*U) δ δn δflat 0 (by simpa using row 2)
  have bReg : rationalDerivative (J B*V)=0 ∨ 0≤ ord x (rationalDerivative (J B*V)) := by
    rw [Vq,← mul_div_assoc,← map_mul]
    exact rational_derivative_contact_of_dvd x (B*U) δ δn δflat 0 (by simpa using row 1)
  have pc := mixed_wronskian_contact x A h U δ p' 0 0 un δn pN pS
    (by simpa using row 2) (by simpa using hrow)
  have rc := mixed_wronskian_contact x B h U δ r' 0 0 un δn rN rS
    (by simpa using row 1) (by simpa using hrow)
  rw [← Vq] at pc rc
  have pContact : 0≤ ord x ((J p')^2*V) := by
    rw [ord_mul _ (pow_ne_zero 2 (jn _ pN)) vn,ord_pow _ (jn _ pN),ord_algebraMap]
    omega
  have rContact : 0≤ ord x ((J r')^2*V) := by
    rw [ord_mul _ (pow_ne_zero 2 (jn _ rN)) vn,ord_pow _ (jn _ rN),ord_algebraMap]
    omega
  have centre : J R=J Q*v^2 := by
    simpa only [R,Q,v,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.centre
  have rV : J r'=J Q*V^2 := by
    simp only [r',V,map_add,map_mul,map_pow,add_pow_char _ _ 2]
    rw [centre]
    ring
  have det : (J P)^2+J Q*J R=(J M)^2*kRoot^2 := by
    simpa only [P,Q,R,M,kRoot,map_add,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.determinant
  have det' : (J p')^2+J Q*J r'=(J M)^2*kRoot^2 := by
    simp only [p',r',map_add,map_mul,map_pow,add_pow_char _ _ 2,mul_pow]
    linear_combination det+CharTwo.two_eq_zero (R := Lx)*(J Q)^2*(J liftY)^2
  have qV : J Q*V+J p'=J M*kRoot := by
    have h : (J Q*V+J p')^2=(J M*kRoot)^2 := by
      rw [add_pow_char _ _ 2,mul_pow,mul_pow]
      rw [rV] at det'
      linear_combination det'
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun h => h.trans (CharTwo.neg_eq _))
  have srcEq : src=M*e^8+d^8 := by
    simpa only [src,M,d,e,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add] using
      congrArg (Polynomial.map jK) data.source_form
  have srcDer : src.derivative=C (jK (Ndom.coeff 1))*e^8 := by
    simpa only [src,e,← derivative_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C] using
      congrArg (Polynomial.map jK) data.source_derivative
  have lamN : jK (Ndom.coeff 1)≠0 := (_root_.map_ne_zero jK).mpr locator_structure.2.1
  have srcD : src.derivative≠0 := by rw [srcDer]; exact mul_ne_zero (C_ne_zero.mpr lamN) (pow_ne_zero 8 en)
  have srcN : src≠0 := fun z => srcD (by rw [z,derivative_zero])
  have cop : IsCoprime d e := data.coprime.map (Polynomial.mapRingHom jK)
  have srcV := beta_source_root_classification M d e src (jK (Ndom.coeff 1)) lamN cop srcEq srcDer x
  have yBound : src.rootMultiplicity x≤1 := by
    by_cases root : src.eval x=0
    · have unit : e.eval x≠0 := fun z => (srcV.2 z) root
      have deriv : src.derivative.eval x≠0 := by rw [srcDer,eval_mul,eval_C,eval_pow]; exact mul_ne_zero lamN (pow_ne_zero 8 unit)
      have lo := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero src x srcD
      rw [rootMultiplicity_eq_zero deriv] at lo
      omega
    · rw [rootMultiplicity_eq_zero root]
      omega
  have yu (pos : 0< d.rootMultiplicity x) : src.rootMultiplicity x=0 := by
    have h := (srcV.1 ((rootMultiplicity_pos dn).mp pos))
    apply rootMultiplicity_eq_zero
    change src.eval x≠0
    rw [h.2.1]
    exact mul_ne_zero mu (pow_ne_zero 8 h.1)
  obtain ⟨gamma,ge,kform⟩ := data.rootK_form
  have gammaN : gamma≠0 := by intro z; rw [z,zero_pow (by decide)] at ge; exact locator_structure.2.1 ge.symm
  have castGN : J (C (jK gamma))≠0 := jn _ (C_ne_zero.mpr ((_root_.map_ne_zero jK).mpr gammaN))
  have kForm : kRoot=J A*(J (C (jK gamma))*rho)^2 := by
    simpa only [kRoot,A,rho,map_mul,map_pow,extend_algebraMap,Polynomial.map_C] using congrArg (extend jK) kform
  have kShape : ord x kRoot=(A.rootMultiplicity x : ℤ)+2*ord x rho := by
    rw [kForm,ord_mul _ (jn _ an) (pow_ne_zero 2 (mul_ne_zero castGN rn)),ord_pow _ (mul_ne_zero castGN rn),
      ord_mul _ castGN rn,ord_algebraMap,ord_algebraMap,rootMultiplicity_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
  let f₁ := extend jK (rationalOdd (nativeBetaCoefficient D)/(planeMap data.e)^4)
  have f₁n : f₁≠0 := (_root_.map_ne_zero (extend jK)).mpr (div_ne_zero data.odd_ne
    (pow_ne_zero 4 (fun z => data.e_ne ((IsFractionRing.injective K[X] (FractionRing K[X])) (by simpa using z)))))
  have qf : J Q=f₁*(J d)^4 := by
    simpa only [Q,f₁,d,map_mul,map_pow,extend_algebraMap] using congrArg (extend jK) data.wronskian_form
  have af : J (C (jK (Ndom.coeff 1)))*(J A*J B/J M)=f₁^2*J src := by
    simpa only [nativeBetaCoefficient,A,B,M,src,f₁,map_mul,map_div₀,map_pow,Polynomial.map_C,
      extend_algebraMap,Polynomial.map_mul] using congrArg (extend jK) data.coefficient_form
  have of₁ := congrArg (ord x) qf
  rw [ord_algebraMap,ord_mul _ f₁n (pow_ne_zero 4 (jn _ dn)),ord_pow _ (jn _ dn),ord_algebraMap] at of₁
  have of₂ := congrArg (ord x) af
  rw [ord_mul _ (jn _ (C_ne_zero.mpr lamN)) (div_ne_zero (mul_ne_zero (jn _ an) (jn _ bn')) (jn _ mn)),
    ord_div _ (mul_ne_zero (jn _ an) (jn _ bn')) (jn _ mn),ord_mul _ (jn _ an) (jn _ bn'),mord,
    ord_mul _ (pow_ne_zero 2 f₁n) (jn _ srcN),ord_pow _ f₁n,ord_algebraMap,rootMultiplicity_C,
    ord_algebraMap,ord_algebraMap,ord_algebraMap] at of₂
  have qShape : 2*(Q.rootMultiplicity x : ℤ)=(A.rootMultiplicity x : ℤ)+B.rootMultiplicity x-
      src.rootMultiplicity x+8*d.rootMultiplicity x := by omega
  let third := J A*(J M)^3*J src*rho^4/(J d)^8
  have thirdN : third≠0 := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (jn _ an)
    (pow_ne_zero 3 (jn _ mn))) (jn _ srcN)) (pow_ne_zero 4 rn)) (pow_ne_zero 8 (jn _ dn))
  have cExpr : J C0=J A*v^4+J B*v^2+third := by
    simpa only [C0,A,B,v,M,src,rho,d,third,map_add,map_mul,map_pow,map_div₀,extend_algebraMap] using
      congrArg (extend jK) data.quartic_value
  have cForm : J h=J A*V^4+J B*V^2+third := by
    simp only [h,map_add,map_mul,map_pow,cExpr]
    rw [show V^4=v^4+(J liftY)^4 from add_pow_char_pow v (J liftY) 2 2,
      show V^2=v^2+(J liftY)^2 from add_pow_char v (J liftY) 2]
    ring
  have thirdOrd : ord x third=(A.rootMultiplicity x : ℤ)+src.rootMultiplicity x+4*ord x rho-
      8*d.rootMultiplicity x := by
    unfold third
    rw [ord_div _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (jn _ an) (pow_ne_zero 3 (jn _ mn)))
      (jn _ srcN)) (pow_ne_zero 4 rn)) (pow_ne_zero 8 (jn _ dn)),
      ord_mul _ (mul_ne_zero (mul_ne_zero (jn _ an) (pow_ne_zero 3 (jn _ mn))) (jn _ srcN)) (pow_ne_zero 4 rn),
      ord_mul _ (mul_ne_zero (jn _ an) (pow_ne_zero 3 (jn _ mn))) (jn _ srcN),ord_mul _ (jn _ an) (pow_ne_zero 3 (jn _ mn)),
      ord_pow _ (jn _ mn),ord_pow _ rn,ord_pow _ (jn _ dn),mord,ord_algebraMap,ord_algebraMap,ord_algebraMap]
    ring
  have actual := exterior_beta_orders_of_regular_rows x A B h p' Q r' V (J M) kRoot third (ord x rho)
    (d.rootMultiplicity x) (src.rootMultiplicity x) an bn' hn pN qn' rN vn (jn _ mn) kn thirdN vo mord
    (Int.natCast_nonneg _) ⟨Int.natCast_nonneg _,by exact_mod_cast yBound⟩
    (fun pos => by exact_mod_cast yu (by exact_mod_cast pos))
    kShape qShape qV rV cForm thirdOrd pContact rContact aReg bReg
  have poles (td : d.rootMultiplicity x=0) (pole : ord x rho<0) :
      BetaExteriorPoleBound (A.rootMultiplicity x) (B.rootMultiplicity x) (ord x rho) (src.rootMultiplicity x) := by
    let lam := J (C (jK (Ndom.coeff 1)))
    have lamNe : lam≠0 := jn _ (C_ne_zero.mpr lamN)
    have lamOrd : ord x lam=0 := by unfold lam; rw [ord_algebraMap,rootMultiplicity_C,Nat.cast_zero]
    have Md : rationalDerivative (J M)=lam := by
      unfold M lam
      rw [rationalDerivative_algebraMap,derivative_map,locator_structure.1,Polynomial.map_C]
    have pwr := actual.middle_wronskian_contact
    have swr : 5*(-ord x V)≤ ord x (J A)+ord x (J B)-(src.rootMultiplicity x : ℤ) := by
      rw [ord_algebraMap,ord_algebraMap]
      omega
    have parity : (ord x (J A)+ord x (J B)-(src.rootMultiplicity x : ℤ))%2=0 := by
      rw [ord_algebraMap,ord_algebraMap]
      omega
    have expanded : J h=J A*V^4+J B*V^2+J A*(J M)^3*(J M*(J e)^8+(J d)^8)*rho^4/(J d)^8 := by
      unfold third at cForm
      rw [srcEq] at cForm
      simpa only [map_add,map_mul,map_pow] using cForm
    have ordB : 0≤ ord x (J B) := by rw [ord_algebraMap]; exact Int.natCast_nonneg _
    have ordh : 0≤ ord x (J h) := by rw [ord_algebraMap]; exact Int.natCast_nonneg _
    have row := beta_exterior_off_numerator_pole_strong x (J A) (J B) (J h) V (J M) (J d) (J e) rho lam
      (src.rootMultiplicity x) (jn _ an) (jn _ bn') vn (jn _ mn) (jn _ dn) rn lamNe mord lamOrd Md ordB ordh
      pole expanded swr parity ⟨Int.natCast_nonneg _,by exact_mod_cast yBound⟩
    simpa only [BetaExteriorPoleBound,ord_algebraMap] using row
  exact ⟨liftY,flat,actual,poles⟩

theorem native_beta_exterior_orders_and_poles {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (data : NativeFlatBetaData S p q r) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) (x : L)
    (outside : ∀ i : BinaryIRSProfile.Index, jK (BinaryIRSProfile.domain i)≠x) :
    ∃ liftY : L[X], liftY.derivative=0 ∧
      BetaExteriorOrders (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
        (ord x (extend jK data.R)) ((data.d.map jK).rootMultiplicity x)
        ((data.source.map jK).rootMultiplicity x) ((q.map jK).rootMultiplicity x)
        (ord x (extend jK data.rootK)) (-ord x (extend jK (planeValue S)+J liftY)) ∧
      (((data.d.map jK).rootMultiplicity x)=0 → ord x (extend jK data.R)<0 →
        BetaExteriorPoleClass (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
          (ord x (extend jK data.R)) ((data.source.map jK).rootMultiplicity x)) := by
  obtain ⟨liftY,flat,row,poles⟩ := native_beta_exterior_orders_and_pole_bounds data bn qn p2 q2 r2 x outside
  exact ⟨liftY,flat,row,fun t p => (poles t p).to_class row.middle_nonnegative p row.source_order⟩

theorem native_beta_exterior_off_numerator_pole_bound {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (data : NativeFlatBetaData S p q r) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) (x : L)
    (outside : ∀ i : BinaryIRSProfile.Index, jK (BinaryIRSProfile.domain i)≠x)
    (away : (data.d.map jK).rootMultiplicity x=0) (pole : ord x (extend jK data.R)<0) :
    BetaExteriorPoleBound (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
      (ord x (extend jK data.R)) ((data.source.map jK).rootMultiplicity x) := by
  obtain ⟨_,_,_,h⟩ := native_beta_exterior_orders_and_pole_bounds data bn qn p2 q2 r2 x outside
  exact h away pole

theorem native_beta_exterior_orders {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}
    (data : NativeFlatBetaData S p q r) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) (x : L)
    (outside : ∀ i : BinaryIRSProfile.Index, jK (BinaryIRSProfile.domain i)≠x) :
    ∃ liftY : L[X], liftY.derivative=0 ∧
      BetaExteriorOrders (((D.gj 2).map jK).rootMultiplicity x) (((D.gj 1).map jK).rootMultiplicity x)
        (ord x (extend jK data.R)) ((data.d.map jK).rootMultiplicity x)
        ((data.source.map jK).rootMultiplicity x) ((q.map jK).rootMultiplicity x)
        (ord x (extend jK data.rootK)) (-ord x (extend jK (planeValue S)+J liftY)) := by
  obtain ⟨liftY,flat,row,_⟩ := native_beta_exterior_orders_and_poles data bn qn p2 q2 r2 x outside
  exact ⟨liftY,flat,row⟩

end Native


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceBetaExteriorRows6407

-- merged module NativePlaceBetaGeometricRows6407
section Merged_NativePlaceBetaGeometricRows6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorNative B6407TerminalResultant B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1900000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
local notation "jK" => (algebraMap K L)
local notation "J" => (algebraMap L[X] (FractionRing L[X]))

/-- The geometric place alternatives in common actual divisor coordinates.
In the order-zero original class the pole witness is nonnegative. -/
theorem native_beta_geometric_rows {D : KerD45Data} {S : KerD45Syzygy D}
    {p q r : K[X]} (data : NativeFlatBetaData S p q r) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative) (q2 : q^2=(D.gj 2*D.gj 1).derivative)
    (r2 : r^2=(D.gj 1*D.gj 0).derivative) (small : ∀ i, D.k i≤4) (x : L) :
    let a := (((D.gj 2).map jK).rootMultiplicity x : ℤ)
    let H := ord x (J ((D.gj 1).map jK)/J (Ndom.map jK))
    let ρ := ord x (extend jK data.R)
    let τ := ((data.d.map jK).rootMultiplicity x : ℤ)
    let yₙ := ((data.source.map jK).rootMultiplicity x : ℤ)
    let θ := ((q.map jK).rootMultiplicity x : ℤ)
    let γ := ord x (extend jK data.rootK)
    (∃ i : I, jK (BinaryIRSProfile.domain i)=x ∧ ∃ m : ℤ,
      (D.k i=0 → 0≤ m) ∧ BetaNodeOrders (D.k i) a H ρ τ yₙ θ γ m ∧
        (0<τ → BetaNodeRootOrder a H ρ τ m (betaContactConstant (D.k i)))) ∨
    ((∀ i : I,jK (BinaryIRSProfile.domain i)≠x) ∧ ∃ m : ℤ,
      BetaExteriorOrders a H ρ τ yₙ θ γ m ∧ (τ=0 → ρ<0 → BetaExteriorPoleClass a H ρ yₙ)) := by
  dsimp only
  by_cases image : ∃ i : I, jK (BinaryIRSProfile.domain i)=x
  · obtain ⟨i,rfl⟩ := image
    refine Or.inl ⟨i,rfl,?_⟩
    let k := BinaryIRSProfile.domain i
    have Mn : Ndom≠0 := fun z => by have h := locator_degree; rw [z,natDegree_zero] at h; omega
    have pn (p : K[X]) (hn : p≠0) : planeMap p≠0 :=
      fun z => hn ((IsFractionRing.injective K[X] (FractionRing K[X])) (by simpa using z))
    have ratioNe : planeMap (D.gj 1)/planeMap Ndom≠0 := div_ne_zero (pn _ bn) (pn _ Mn)
    have ratioMap : J ((D.gj 1).map jK)/J (Ndom.map jK)=extend jK (planeMap (D.gj 1)/planeMap Ndom) := by
      rw [map_div₀,extend_algebraMap,extend_algebraMap]
    rw [ratioMap,ord_extend jK k _ ratioNe,ord_extend jK k _ data.R_ne,ord_extend jK k _ data.rootK_ne]
    simp only [←eq_rootMultiplicity_map (jK).injective]
    obtain ⟨liftY,flat,jets,ne,row,shape⟩ := native_beta_node_orders_and_root_shape data i (small i) bn qn p2 q2 r2
    let m := -ord k (planeValue S+planeMap liftY)
    by_cases zero : D.k i=0
    · have r : BetaNodeOrders 0 ((D.gj 2).rootMultiplicity k) (ord k (planeMap (D.gj 1)/planeMap Ndom))
          (ord k data.R) (data.d.rootMultiplicity k) (data.source.rootMultiplicity k) (q.rootMultiplicity k)
          (ord k data.rootK) m := by simpa only [zero] using row
      refine ⟨max 0 m,fun _ => le_max_left _ _,?_,?_⟩
      · simpa only [zero] using r.zero_contact_truncate
      · intro ht
        have c0 : betaContactConstant 0=0 := by decide
        rw [zero,c0]
        have s := shape (by exact_mod_cast ht)
        exact r.zero_contact_root_shape_truncate ht (by simpa only [zero,c0] using s)
    · exact ⟨m,fun z => (zero z).elim,row,fun ht => shape (by exact_mod_cast ht)⟩
  have outside (i : I) : jK (BinaryIRSProfile.domain i)≠x := fun h => image ⟨i,h⟩
  refine Or.inr ⟨outside,?_⟩
  have unit := map_locator_at x outside
  have Mn : Ndom.map jK≠0 := fun z => unit (by rw [z,eval_zero])
  have bn' := (Polynomial.map_ne_zero_iff (jK).injective).mpr bn
  rw [ord_fraction _ bn' Mn,rootMultiplicity_eq_zero unit,Nat.cast_zero,sub_zero]
  obtain ⟨liftY,flat,row,poles⟩ := native_beta_exterior_orders_and_poles data bn qn p2 q2 r2 x outside
  exact ⟨-ord x (extend jK (planeValue S)+J liftY),row,fun ht => poles (by exact_mod_cast ht)⟩



end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

end Merged_NativePlaceBetaGeometricRows6407
