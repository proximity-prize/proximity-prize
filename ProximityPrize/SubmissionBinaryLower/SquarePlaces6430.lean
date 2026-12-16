import ProximityPrize.SubmissionBinaryLower.FlatProjection6430
set_option Elab.async false
/- The translated contacts follow the native first-discriminant place proof.
   In the square case the middle derivative rules out a saturated pole at an odd leading root. -/
namespace ProximityPrize.SubmissionBinaryLower.Square6430

open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407NativeLabelAssembly
open B6407TerminalResultant B6407ExteriorNative B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500
section NativeGlobal311

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p ≠ 0) : planeMap p ≠ 0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private theorem Mn : planeMap Ndom ≠ 0 := nz _ (fun z => by
  have h := locator_degree
  rw [z, natDegree_zero] at h
  omega)

private theorem square_local {a b Q M k u V : G} (x : L) (e m i c : ℤ)
    (bn : b ≠ 0) (me : ord x M=e) (site : i=0 ∨ i=1) (cs : c=0 ∨ c=1)
    (a0 : 0≤ ord x a) (bH : -i≤ ord x b-e)
    (ab : ord x a+ord x b=ord x M+2*ord x Q)
    (m0 : 0≤ m) (mC : m+4*c≤2*ord x Q)
    (kC : 2*((m+1)/2)-2*i+4*c≤ ord x k)
    (uC : -ord x u≤ max 0 (2*m-ord x Q)+2*i)
    (deep : 0< m → V≠0 ∧ ord x V=e-i-m)
    (bd : rationalDerivative (b*V)=0 ∨ 2*(e-i)≤ ord x (rationalDerivative (b*V))) :
    6*c≤ ord x k+ord x u+ord x Q+4*i ∧
      5*c+ord x a%2≤ ord x k+ord x u+ord x Q+5*i ∧
      6*c≤ ord x u+3*ord x Q+2*i ∧
      5*c+ord x a%2≤ ord x u+3*ord x Q+3*i := by
  have h : 6*c≤ ord x k+ord x u+ord x Q+4*i := by
    clear * - mC kC uC m0 cs; omega
  have h₃ : 6*c≤ ord x u+3*ord x Q+2*i := by
    clear * - mC uC m0 cs; omega
  have impossible (ii : i=0) (ao : ord x a%2=1) (mm : m=2*ord x Q) (mp : 0< m) : False := by
    obtain ⟨vn,vo⟩ := deep mp
    have bv : ord x (b*V)=2*e-ord x a := by
      rw [ord_mul x bn vn]
      linarith only [ii,mm,vo,ab,me]
    obtain ⟨nd,od⟩ := rational_derivative_odd_order x (mul_ne_zero bn vn)
      (by clear * - ao bv; omega)
    have cb := bd.resolve_left nd
    clear * - cb od ii a0 bv; omega
  have outside : ¬ (i=0 ∧ ord x a%2=1 ∧ m=2*ord x Q ∧ 0< m) := fun h => impossible h.1 h.2.1 h.2.2.1 h.2.2.2
  refine ⟨h,?_,h₃,?_⟩
  · clear * - mC kC uC m0 cs site h ab me a0 bH outside; omega
  · clear * - mC uC m0 cs site h₃ ab me a0 bH outside; omega

theorem square_places {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]}
    (d : NativeNonzeroSquareData s p q r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0) (x : L) :
    let k := ext (nativeDeterminantValue p q r)
    let u := ext (nativeShiftedQuotient s q r)
    let Q := ext (planeMap q)
    let a := ext (planeMap (D.gj 2))
    let i := squarePolarAllowance D x
    let c := alphaThreeCredit D x
    6*c≤ ord x k+ord x u+ord x Q+4*i ∧
      5*c+ord x a%2≤ ord x k+ord x u+ord x Q+5*i ∧
      6*c≤ ord x u+3*ord x Q+2*i ∧
      5*c+ord x a%2≤ ord x u+3*ord x Q+3*i := by
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let M := ext (planeMap Ndom)
  let v := ext (planeValue s)
  let P₀ := ext (planeMap p)
  let Q₀ := ext (planeMap q)
  let B₀ := ext (planeMap r)
  let k := ext (nativeDeterminantValue p q r)
  let u := ext (nativeShiftedQuotient s q r)
  let i₀ := squarePolarAllowance D x
  let c₀ := alphaThreeCredit D x
  have aN : a ≠ 0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have bN : b ≠ 0 := (_root_.map_ne_zero ext).mpr (nz _ bn)
  have mN : M ≠ 0 := (_root_.map_ne_zero ext).mpr Mn
  have qN : Q₀ ≠ 0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have kN : k ≠ 0 := (_root_.map_ne_zero ext).mpr (native_determinant_nonzero s p q r p2 q2 r2)
  have uN : u ≠ 0 := (_root_.map_ne_zero ext).mpr (native_shifted_quotient_nonzero s p0 q r q2 r2)
  let l := ext (planeMap (C (Ndom.coeff 1)))
  have ln : l≠0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
  have lc : ord x l=0 := extended_constant_order x _
  have ab : l*(a*b)=M*Q₀^2 := by
    simpa only [l,a,b,M,Q₀,map_mul,map_pow] using congrArg (fun z => ext (planeMap z)) d.q_square
  have abOrd := congrArg (ord x) ab
  rw [ord_mul x ln (mul_ne_zero aN bN),lc,zero_add,ord_mul x aN bN,
    ord_mul x mN (pow_ne_zero 2 qN),ord_pow x qN] at abOrd
  change ord x a+ord x b=ord x M+2*ord x Q₀ at abOrd
  have cs : c₀=0 ∨ c₀=1 := by unfold c₀ alphaThreeCredit; split <;> simp
  have det : M ^ 2 * k = P₀ ^ 2 + Q₀ * B₀ := by
    have h : (planeMap Ndom) ^ 2 * nativeDeterminantValue p q r = (planeMap p) ^ 2 + planeMap q * planeMap r := by
      unfold nativeDeterminantValue
      rw [mul_comm ((planeMap Ndom) ^ 2), div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
    simpa only [M, k, P₀, Q₀, B₀, map_mul, map_pow, map_add] using congrArg ext h
  have quo : M ^ 2 * u = B₀ + Q₀ * v ^ 2 := by
    have h : (planeMap Ndom) ^ 2 * nativeShiftedQuotient s q r = planeMap r + planeMap q * (planeValue s) ^ 2 := by
      unfold nativeShiftedQuotient
      rw [mul_comm ((planeMap Ndom) ^ 2), div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
    simpa only [M, u, B₀, Q₀, v, map_mul, map_pow, map_add] using congrArg ext h
  have poll (p : K[X]) : 0 ≤ ord x (ext (planeMap p)) := by rw [extended_polynomial_order]; positivity
  have a0 : 0 ≤ ord x a := poll _
  have b0 : 0 ≤ ord x b := poll _
  let shiftedV (y : K) := ext (planeValue s + planeMap (C y))
  let shiftedP (y : K) := ext (planeMap (p + q * C y))
  let shiftedR (y : K) := ext (planeMap (r + q * (C y) ^ 2))
  have off (e : ℤ) (me : ord x M=e) (low : i₀=e) (site : e=0 ∨ e=1) (credit : c₀=0) :
      6*c₀≤ ord x k+ord x u+ord x Q₀+4*i₀ ∧
      5*c₀+ord x a%2≤ ord x k+ord x u+ord x Q₀+5*i₀ ∧
      6*c₀≤ ord x u+3*ord x Q₀+2*i₀ ∧
      5*c₀+ord x a%2≤ ord x u+3*ord x Q₀+3*i₀ := by
    have Pv : 0 ≤ ord x (P₀ ^ 2 * v) := polynomial_product_regular s 2 0 p p2 x
    have Qv : 0 ≤ ord x (Q₀ ^ 2 * v) := polynomial_product_regular s 2 1 q q2 x
    have Bv : 0 ≤ ord x (B₀ ^ 2 * v) := polynomial_product_regular s 1 0 r r2 x
    obtain ⟨m, m0, mC, kC, uC, _, _, deep⟩ := alpha_plane_off_high_full (p := P₀) (q := Q₀) (r := B₀) (V := v)
      (M := M) (k := k) (U := u) x qN mN kN uN det quo e me (poll _) (poll _) (poll _) Pv Qv Bv
    have bd := coefficient_derivative_regular s 1 x
    rw [credit,low]
    exact square_local (a:=a) (Q:=Q₀) (k:=k) (u:=u) (V:=v) x e m e 0
      bN me site (Or.inl rfl) a0 (by linarith only [b0]) abOrd m0
      (by simpa using mC) (by simpa using kC) uC
      (by simpa only [sub_self,zero_sub] using deep) (Or.inr (by rw [sub_self, mul_zero]; exact bd))
  by_cases loc : ∃ j : I, x = jK (BinaryIRSProfile.domain j)
  · obtain ⟨j, ix⟩ := loc
    have me : ord x M = 1 := square_polar_order_locator x ⟨j, ix⟩
    have cr := alphaThreeCredit_at D j x ix
    by_cases hi : 2 ≤ D.k j
    · have low : i₀ = 0 := by
        unfold i₀ squarePolarAllowance
        apply if_neg
        intro hx
        obtain ⟨i, mi, h⟩ := Finset.mem_map.mp hx
        change jK (BinaryIRSProfile.domain i) = x at h
        have ij := BinaryIRSProfile.domain.injective ((jK).injective (h.trans ix))
        have bad := (Finset.mem_filter.mp mi).2
        rw [ij] at bad; omega
      let y := D.y j
      let yy := ext (planeMap (C y))
      have vY : shiftedV y = v + yy := by simp only [shiftedV, v, yy, map_add]
      have pY : shiftedP y = P₀ + Q₀ * yy := by simp only [shiftedP, P₀, Q₀, yy, map_add, map_mul]
      have rY : shiftedR y = B₀ + Q₀ * yy ^ 2 := by simp only [shiftedR, B₀, Q₀, yy, map_add, map_mul, map_pow]
      obtain ⟨_, e₂, e₃⟩ := translated_sums Q₀ P₀ B₀ v yy
      have dY : M ^ 2 * k = (shiftedP y) ^ 2 + Q₀ * shiftedR y := by rw [pY, rY, e₂]; exact det
      have uY : M ^ 2 * u = shiftedR y + Q₀ * (shiftedV y) ^ 2 := by rw [vY, rY, e₃]; exact quo
      have credit : c₀ = (if D.k j = 3 then 1 else 0) := cr
      have c0 : 0 ≤ c₀ := by rw [credit]; split <;> omega
      have co := alpha_high_contact_extension s j hi (cap j) (primitive j) bn p q r qn p2 q2 r2 x ix
      have co' : (shiftedP y = 0 ∨ 1 + 2 * c₀ ≤ ord x (shiftedP y)) ∧ 2 * c₀ ≤ ord x Q₀ ∧
          (shiftedR y = 0 ∨ 2 + 2 * c₀ ≤ ord x (shiftedR y)) ∧
          (shiftedV y ≠ 0 → ord x (shiftedV y) ≤ 0 →
            (shiftedP y = 0 ∨ 3 + 4 * c₀ ≤ 2 * ord x (shiftedP y) + ord x (shiftedV y)) ∧
            1 + 4 * c₀ ≤ 2 * ord x Q₀ + ord x (shiftedV y) ∧
              (shiftedR y = 0 ∨ 5 + 4 * c₀ ≤ 2 * ord x (shiftedR y) + ord x (shiftedV y))) := by
        rw [credit]; exact co
      obtain ⟨pC, qC, rC, mix⟩ := co'
      obtain ⟨m, m0, mC, kC, uC, _, _, deep⟩ := alpha_plane_high_full (p := shiftedP y) (q := Q₀)
        (r := shiftedR y) (V := shiftedV y) (M := M) (k := k) (U := u)
        x qN mN kN uN dY uY me c₀ c0 pC qC rC mix
      have b1 : 1 ≤ ord x b := by
        dsimp only [b]
        rw [ix, extended_polynomial_order, ← eq_rootMultiplicity_map (jK).injective]
        have d := (rootMultiplicity_pos bn).mpr (native_middle_root_of_high_site j hi)
        omega
      obtain ⟨ad, bd⟩ := native_high_shifted_contacts s j (cap j)
      have bd' : rationalDerivative (b * shiftedV y) = 0 ∨ 2 * (1 - i₀) ≤ ord x (rationalDerivative (b * shiftedV y)) := by
        dsimp only [b, shiftedV]
        rw [low, ← map_mul, rationalDerivative_extend, ix]
        have d : (2 : ℤ) ≤ ↑(2 * D.k j - 2 : ℕ) := by omega
        exact extended_order_at_least _ _ 2 (bd.imp_right (d.trans ·))
      exact square_local (a:=a) (Q:=Q₀) (k:=k) (u:=u) (V:=shiftedV y) x 1 m i₀ c₀
        bN me (Or.inl low) cs a0 (by rw [low]; linarith only [b1]) abOrd m0 mC
        (by simpa only [low,mul_zero,sub_zero] using kC)
        (by simpa only [low,mul_zero,add_zero] using uC)
        (by simpa only [low,sub_zero] using deep) bd'
    · have low : i₀ = 1 := by
        unfold i₀ squarePolarAllowance
        apply if_pos
        exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ix.symm⟩
      have credit : c₀ = 0 := by rw [show c₀ = alphaThreeCredit D x from rfl, cr, if_neg (by omega)]
      exact off 1 me low (Or.inr rfl) credit
  · have me : ord x M = 0 := square_polar_order_locator_exterior x loc
    have low : i₀ = 0 := by
      unfold i₀ squarePolarAllowance
      apply if_neg
      intro h
      obtain ⟨i, _, e⟩ := Finset.mem_map.mp h
      exact loc ⟨i, e.symm⟩
    exact off 0 me low (Or.inl rfl) (alphaThreeCredit_exterior D x loc)

end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.Square6430

