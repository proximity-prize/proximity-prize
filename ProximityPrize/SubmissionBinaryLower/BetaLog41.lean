import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceNonzeroSquareContacts6407
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaTerminalLogRoot6430
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralPoleContacts6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceSquareBranch6407
set_option Elab.async false
/-!
The fourth power comparison can be sharpened at a positive numerator
root by removing its leading locator correction. The logarithm used
here has support on the three factors already present in the beta sum.
-/
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
variable {D : KerD45Data} {S : KerD45Syzygy D} {p q r : K[X]}

section
variable {F : Type} [Field F] [CharP F 2] [PerfectRing F 2]

omit [PerfectRing F 2] in
private theorem quartic_clean41 (a b c M s R d e V : FractionRing F[X]) (dn : d≠0)
    (form : s=M*e^8+d^8)
    (quartic : c=a*V^4+b*V^2+a*M^3*s*R^4/d^8) :
    a*(V+M*R*e^2/d^2)^4 = c+b*V^2+a*M^3*R^4 := by
  have frac : a*M^3*s*R^4/d^8 = a*(M*R*e^2/d^2)^4+a*M^3*R^4 := by
    rw [form]
    field_simp [dn]

  rw [show (V+M*R*e^2/d^2)^4 = V^4+(M*R*e^2/d^2)^4 from
    add_pow_char_pow V (M*R*e^2/d^2) 2 2, quartic, frac]
  linear_combination -(CharTwo.add_self_eq_zero (b*V^2)) - (CharTwo.add_self_eq_zero (a*M^3*R^4))

private theorem quartic_log41 (x : F) (a b c M s R d e V : FractionRing F[X])
    (an : a≠0) (Mn : M≠0) (sn : s≠0) (Rn : R≠0) (dn : d≠0) (en : e≠0)
    (form : s=M*e^8+d^8) (quartic : c=a*V^4+b*V^2+a*M^3*s*R^4/d^8)
    (da : 0≤ ord x (∂ (a*V))) (dl : ∂ (a*s*R)≠0)
    (α ρ τ δ : ℤ) (δl : 0≤δ) (δh : δ≤1)
    (ha : ord x a=α) (hs : ord x s=δ) (hr : ord x R=ρ)
    (hd : ord x d=τ) (he : ord x e=0)
    (hb : 0≤ ord x b) (hc : 0≤ ord x c) (hm : 0≤ ord x M)
    (hv : V=0 ∨ -(2*τ-ρ-δ)≤ ord x V)
    (alo : 0≤α) (ahi : α≤τ) (rlo : 0≤ρ) (win : 2*ρ≤τ) (tlo : 8≤τ) :
    4*τ-2*ρ-α-6 ≤ 4*ord x (∂ (a*s*R)/(a*s*R)) := by
  let wq := V+M*R*e^2/d^2
  let baseq := a*s*R
  let denq := 1/(e^3*d)
  have un : baseq≠0 := mul_ne_zero (mul_ne_zero an sn) Rn
  have zn : denq≠0 := div_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero _ en) dn)
  have low : 3*α-4*τ+2*ρ+2*δ≤4*ord x (a*wq) ∨ a*wq=0 := by
    by_cases wn : wq=0
    · exact Or.inr (by rw [wn,mul_zero])
    left
    have eq : a*wq^4=c+b*V^2+a*M^3*R^4 := quartic_clean41 a b c M s R d e V dn form quartic
    have jn : a*wq^4≠0 := mul_ne_zero an (pow_ne_zero _ wn)
    let u := -4*τ+2*ρ+2*δ
    have lowB : b*V^2=0 ∨ u≤ ord x (b*V^2) := by
      by_cases bn : b=0
      · exact Or.inl (by rw [bn,zero_mul])
      rcases hv with zero|hv'
      · exact Or.inl (by rw [zero,zero_pow (by decide),mul_zero])
      by_cases vn : V=0
      · exact Or.inl (by rw [vn,zero_pow (by decide),mul_zero])
      right
      rw [ord_mul _ bn (pow_ne_zero _ vn),ord_pow x vn]
      dsimp only [u]
      omega
    have lowC : c+b*V^2=0 ∨ u≤ ord x (c+b*V^2) := by
      by_cases cn : c+b*V^2=0
      · exact Or.inl cn
      right
      have hh := general_ord_add_lower x cn (Or.inr hc) lowB
      dsimp only [u] at *
      omega
    have lowR : 0≤ ord x (a*M^3*R^4) := by
      rw [ord_mul _ (mul_ne_zero an (pow_ne_zero _ Mn)) (pow_ne_zero _ Rn),
         ord_mul _ an (pow_ne_zero _ Mn),ord_pow _ Mn,ord_pow _ Rn]
      omega
    have hh := general_ord_add_lower x (eq ▸ jn : c+b*V^2+a*M^3*R^4≠0) lowC (Or.inr lowR)
    rw [←eq,ord_mul _ an (pow_ne_zero _ wn),ord_pow _ wn] at hh
    rw [ord_mul _ an wn]
    dsimp only [u] at *
    omega
  let auxq := a*R*(d/e)^6
  have jn : auxq≠0 := mul_ne_zero (mul_ne_zero an Rn) (pow_ne_zero _ (div_ne_zero dn en))
  have j0 : 0≤ ord x auxq := by
    unfold auxq
    rw [ord_mul _ (mul_ne_zero an Rn) (pow_ne_zero _ (div_ne_zero dn en)),ord_mul _ an Rn,
      ord_pow _ (div_ne_zero dn en),ord_div _ dn en]
    omega
  have j1 : ∂ auxq=0 ∨ 0≤ ord x (∂ auxq) := by
    by_cases jz : ∂ auxq=0
    · exact Or.inl jz
    right
    have h := rational_derivative_lower_order x jn jz
    omega
  have ident : baseq*denq^2 = a*wq+(a*V+auxq) := by
    dsimp only [baseq,denq,wq,auxq]
    rw [form,mul_add a V]
    calc
      _ = a*(M*R*e^2/d^2)+a*R*(d/e)^6 := by field_simp [dn,en]
      _ = _ := by linear_combination -(CharTwo.add_self_eq_zero (a*V))
  have de : ∂ baseq*denq^2=∂ (a*wq)+(∂ (a*V)+∂ auxq) := by
    have h := congrArg rationalDerivative ident
    rwa [rationalDerivative_mul,rationalDerivative_square,mul_zero,add_zero,
         rationalDerivative_add,rationalDerivative_add] at h
  have hbase : ∂ (a*V)+∂ auxq=0 ∨ 0≤ ord x (∂ (a*V)+∂ auxq) := by
    by_cases h : ∂ (a*V)+∂ auxq=0
    · exact Or.inl h
    exact Or.inr (by simpa using general_ord_add_lower x h (Or.inr da) j1)
  have lo : 3*α-4*τ+2*ρ+2*δ-4≤4*ord x (∂ baseq*denq^2) := by
    by_cases fast : 0≤ ord x (∂ baseq*denq^2)
    · omega
    have nn := mul_ne_zero dl (pow_ne_zero 2 zn)
    change ∂ baseq * denq^2 ≠ 0 at nn
    rw [de] at nn fast ⊢
    by_cases dn' : ∂ (a*wq)=0
    · rw [dn',zero_add] at nn fast
      exact (fast (hbase.resolve_left nn)).elim
    have wn : a*wq≠0 := fun h => dn' (by rw [h,general_derivative_zero])
    have dd := rational_derivative_lower_order x wn dn'
    have h := general_ord_add_lower x nn (Or.inr dd) hbase
    have bound := low.resolve_right wn
    omega
  change 4*τ-2*ρ-α-6 ≤ 4*ord x (∂ baseq/baseq)
  rw [ord_div _ dl un,ord_mul _ (mul_ne_zero an sn) Rn,ord_mul _ an sn]
  rw [ord_mul _ dl (pow_ne_zero 2 zn),ord_pow _ zn] at lo
  have hZ : ord x denq = -τ := by
    dsimp only [denq]
    rw [ord_div _ one_ne_zero (mul_ne_zero (pow_ne_zero _ en) dn),ord_one,
      ord_mul _ (pow_ne_zero _ en) dn,ord_pow _ en]
    omega
  omega

end

noncomputable def NativeFlatBetaData.logBase41 (B : NativeFlatBetaData S p q r) : E :=
  planeMap (D.gj 2)*planeMap B.source*B.R

private theorem nzMap41 (f : K[X]) (h : f≠0) : planeMap f≠0 :=
  fun y => h ((IsFractionRing.injective K[X] E) (by simpa using y))

theorem NativeFlatBetaData.logBase41_ne (B : NativeFlatBetaData S p q r) :
    B.logBase41≠0 := by
  have sn : B.source≠0 := by
    intro z
    have d := B.degree_source
    rw [z,natDegree_zero] at d
    omega
  exact mul_ne_zero (mul_ne_zero (nzMap41 _ D.g2_ne_zero) (nzMap41 _ sn)) B.R_ne

theorem NativeFlatBetaData.logBase41_ord (B : NativeFlatBetaData S p q r) (x : L) :
    ord x (ext B.logBase41) = (((D.gj 2).map jK).rootMultiplicity x:ℤ)+
      ((B.source.map jK).rootMultiplicity x:ℤ)+ord x (ext B.R) := by
  have sn : B.source≠0 := by
    intro z
    have d := B.degree_source
    rw [z,natDegree_zero] at d
    omega
  have a := (_root_.map_ne_zero ext).mpr (nzMap41 _ D.g2_ne_zero)
  have s := (_root_.map_ne_zero ext).mpr (nzMap41 _ sn)
  have r := (_root_.map_ne_zero ext).mpr B.R_ne
  rw [logBase41,map_mul,map_mul,ord_mul _ (mul_ne_zero a s) r,ord_mul _ a s,
    extend_algebraMap,extend_algebraMap,ord_algebraMap,ord_algebraMap]

theorem NativeFlatBetaData.logBase41_local (B : NativeFlatBetaData S p q r) (x : K)
    (liftY : K[X])
    (dl : ∂ B.logBase41≠0)
    (hs : (B.source.rootMultiplicity x : ℤ)=1)
    (ahi : ((D.gj 2).rootMultiplicity x:ℤ)≤(B.d.rootMultiplicity x:ℤ))
    (rlo : 0≤ ord x B.R) (win : 2*ord x B.R≤(B.d.rootMultiplicity x:ℤ))
    (tlo : 8≤(B.d.rootMultiplicity x:ℤ))
    (hv : -ord x (planeValue S+planeMap liftY)≤2*(B.d.rootMultiplicity x:ℤ)-ord x B.R-1) :
    4*(B.d.rootMultiplicity x:ℤ)-2*ord x B.R-((D.gj 2).rootMultiplicity x:ℤ)-6 ≤
      4*ord (jK x) (ext (∂ B.logBase41/B.logBase41)) := by
  have mn : Ndom≠0 := fun h => locator_structure.2.1 (by rw [h,coeff_zero])
  have sn : B.source≠0 := by
    intro z
    have d := B.degree_source
    rw [z,natDegree_zero] at d
    omega
  have ez := beta_source_root_classification _ _ _ _ _ locator_structure.2.1
    B.coprime B.source_form B.source_derivative x
  have ev := (ez.1 ((rootMultiplicity_pos B.d_ne).mp (by omega))).1
  have hv' : planeValue S=0 ∨ -(2*(B.d.rootMultiplicity x:ℤ)-ord x B.R-1)≤ ord x (planeValue S) := by
    by_cases hn : planeValue S=0
    · exact Or.inl hn
    right
    have eq : planeValue S+planeMap liftY+planeMap liftY=planeValue S := by
      rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have hy : 0≤ ord x (planeMap liftY) := by rw [ord_algebraMap]; positivity
    have h := general_ord_add_lower x (eq.symm ▸ hn :
        planeValue S+planeMap liftY+planeMap liftY≠0)
      (Or.inr (le_refl (ord x (planeValue S+planeMap liftY)))) (Or.inr hy)
    rw [eq] at h
    omega
  rw [ord_extend _ _ _ (div_ne_zero dl B.logBase41_ne)]
  refine quartic_log41 x (planeMap (D.gj 2)) (planeMap (D.gj 1)) (planeMap (D.gj 0))
    (planeMap Ndom) (planeMap B.source) B.R (planeMap B.d) (planeMap B.e) (planeValue S)
    (nzMap41 _ D.g2_ne_zero) (nzMap41 _ mn) (nzMap41 _ sn) B.R_ne
    (nzMap41 _ B.d_ne) (nzMap41 _ B.e_ne) ?_ B.quartic_value ?_ dl _ _ _ 1 (by decide) le_rfl
    (ord_algebraMap ..) ?_ rfl (ord_algebraMap ..) ?_ ?_ ?_ ?_ hv' (by positivity) ahi rlo win tlo
  · simpa only [map_add,map_mul,map_pow] using congrArg planeMap B.source_form
  · rw [native_plane_coefficient_derivative,ord_algebraMap]; positivity
  · rwa [ord_algebraMap]
  · rw [ord_algebraMap,rootMultiplicity_eq_zero ev,Nat.cast_zero]
  all_goals rw [ord_algebraMap]; positivity


theorem NativeFlatBetaData.logBase46_outside (B : NativeFlatBetaData S p q r) (x : L)
    (liftY : L[X])
    (dl : ∂ B.logBase41≠0)
    (ha : (((D.gj 2).map jK).rootMultiplicity x:ℤ)=6)
    (hr : ord x (ext B.R)=4)
    (ht : ((B.d.map jK).rootMultiplicity x:ℤ)=16)
    (hs : ((B.source.map jK).rootMultiplicity x:ℤ)=0)
    (hv : -ord x (ext (planeValue S)+algebraMap L[X] G liftY)≤28) :
    3 ≤ ord x (ext (∂ B.logBase41/B.logBase41)) := by
  have mn : Ndom≠0 := fun h => locator_structure.2.1 (by rw [h,coeff_zero])
  have sn : B.source≠0 := by
    intro z
    have d := B.degree_source
    rw [z,natDegree_zero] at d
    omega
  have ev : (B.e.map jK).eval x ≠ 0 := by
    have cop : IsCoprime (B.d.map jK) (B.e.map jK) := B.coprime.map (Polynomial.mapRingHom jK)
    have dn := (Polynomial.map_ne_zero_iff (jK).injective).mpr B.d_ne
    have dv : (B.d.map jK).eval x = 0 := (rootMultiplicity_pos dn).mp (by omega)
    intro bad
    obtain ⟨u,v,h⟩ := cop
    have c := congrArg (eval x) h
    rw [eval_add,eval_mul,eval_mul,eval_one,dv,bad,mul_zero,mul_zero,add_zero] at c
    exact zero_ne_one c
  have hv' : ext (planeValue S)=0 ∨ -(2*(16:ℤ)-4-0)≤ ord x (ext (planeValue S)) := by
    by_cases hn : ext (planeValue S)=0
    · exact Or.inl hn
    right
    let V := ext (planeValue S)
    let lift46 := algebraMap L[X] G liftY
    have eq : V+lift46+lift46=V := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have hy : 0≤ ord x lift46 := by unfold lift46; rw [ord_algebraMap]; positivity
    have h := general_ord_add_lower x (eq.symm ▸ hn : V+lift46+lift46≠0)
      (Or.inr (le_refl (ord x (V+lift46)))) (Or.inr hy)
    rw [eq] at h
    change -ord x (V+lift46) ≤ 28 at hv
    change _ ≤ ord x V
    omega
  have dl' := (_root_.map_ne_zero ext).mpr dl
  rw [←rationalDerivative_extend,logBase41,map_mul,map_mul] at dl'
  rw [map_div₀,←rationalDerivative_extend,logBase41,map_mul,map_mul]
  have goal : 4*(16:ℤ)-2*4-6-6 ≤ 4*ord x
      (∂ (ext (planeMap (D.gj 2))*ext (planeMap B.source)*ext B.R) /
        (ext (planeMap (D.gj 2))*ext (planeMap B.source)*ext B.R)) := by
    refine quartic_log41 x (ext (planeMap (D.gj 2))) (ext (planeMap (D.gj 1))) (ext (planeMap (D.gj 0)))
      (ext (planeMap Ndom)) (ext (planeMap B.source)) (ext B.R)
      (ext (planeMap B.d)) (ext (planeMap B.e)) (ext (planeValue S))
      ((_root_.map_ne_zero ext).mpr (nzMap41 _ D.g2_ne_zero))
      ((_root_.map_ne_zero ext).mpr (nzMap41 _ mn)) ((_root_.map_ne_zero ext).mpr (nzMap41 _ sn))
      ((_root_.map_ne_zero ext).mpr B.R_ne) ((_root_.map_ne_zero ext).mpr (nzMap41 _ B.d_ne))
      ((_root_.map_ne_zero ext).mpr (nzMap41 _ B.e_ne)) ?_ ?_ ?_ dl' 6 4 16 0 le_rfl (by decide)
      ?_ ?_ hr ?_ ?_ ?_ ?_ ?_ hv' (by decide) (by decide) (by decide) (by decide) (by decide)
    · simpa only [map_add,map_mul,map_pow] using congrArg (fun y => ext (planeMap y)) B.source_form
    · simpa only [map_add,map_mul,map_pow,map_div₀] using congrArg ext B.quartic_value
    · rw [←map_mul, rationalDerivative_extend, native_plane_coefficient_derivative,
        extend_algebraMap,ord_algebraMap]
      positivity
    · rwa [extend_algebraMap,ord_algebraMap]
    · rwa [extend_algebraMap,ord_algebraMap]
    · rwa [extend_algebraMap,ord_algebraMap]
    · rw [extend_algebraMap,ord_algebraMap,rootMultiplicity_eq_zero ev,Nat.cast_zero]
    all_goals rw [extend_algebraMap,ord_algebraMap]; positivity
  omega

theorem log_base_sum41 (f : E) (fn : f≠0) (df : ∂ f≠0) (baseq : Finset L)
    (support : ∀ x∉baseq, ord x (ext f)=0) :
    (∑ x∈baseq,ord x (ext (∂ f/f)))≤0 := by
  let g := ∂ (ext f)/ext f
  let V := baseq ∪ ((ratModel g).num.roots.toFinset ∪ (ratModel g).denom.roots.toFinset)
  have hfn := (_root_.map_ne_zero ext).mpr fn
  have hdf : ∂ (ext f) ≠ 0 := by rw [rationalDerivative_extend]; exact (_root_.map_ne_zero ext).mpr df
  have h : (∑ x∈V,ord x g)≤ -1 := by
    rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans Finset.subset_union_right)
      (Finset.subset_union_right.trans Finset.subset_union_right)]
    exact terminal_log_degree hfn hdf
  have point : ∀ x∈V,x∉baseq→0≤ ord x g := by
    intro x _ hx
    have e := terminal_log_lower x hfn hdf
    rw [support x hx] at e
    simpa [g] using e
  have eq : ext (∂ f/f)=g := by rw [map_div₀,←rationalDerivative_extend]
  rw [eq]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (s:=baseq) (t:=V) Finset.subset_union_left point).trans
    (h.trans (by decide))

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

