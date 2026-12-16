import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalSLowerLocal6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalOrderOne6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407HighThreeProfile B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative B6407TerminalCompanion
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 190000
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

private theorem Mn : Ndom≠0 := fun z => by
  have h := locator_degree
  rw [z,natDegree_zero] at h
  omega

private theorem slope_eval_shifted {D : KerD45Data} (s : KerD45Syzygy D) (y : K) :
    let v := planeValue s+planeMap (C y)
    (D.f1.map planeMap).eval (planeValue s)=planeMap (D.gj 2)*v^4+
      planeMap (D.gj 1)*v^2+planeMap (D.f1.eval (C y)) := by
  rw [(mapped_native_contact_forms s).1,native_quartic_at_scalar]
  simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
  exact (quartic_translate_unchanged _ _ _ _ _).symm

theorem NativeAlphaData.TerminalData.order_one_S_order {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    {r : K[X]} (data : A.TerminalData B r)
    (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (j : I) (one : D.k j=1) (x : L) (ix : x=jK (BinaryIRSProfile.domain j)) :
    -2≤ ord x (ext data.S) := by
  let a := ext (planeMap (D.gj 2))
  let b := ext (planeMap (D.gj 1))
  let Q₀ := ext (planeMap q)
  let M := ext (planeMap Ndom)
  let H := ext ((D.f1.map planeMap).eval (planeValue s))
  let g := ext (planeMap A.G)
  let G₁ := ext (planeMap (A.secondG B))
  let yf := ext (planeMap A.Y)
  let Y₁ := ext (planeMap (alphaY (C A.eta) B.num B.den))
  let f₁ := ext A.layer.next
  let f₂ := ext B.next
  let α := ord x a
  let i := squarePolarAllowance D x
  let c := alphaThreeCredit D x
  let γ := ext (planeMap (C A.gamma))
  let zd := ext (planeMap B.den)
  let U := ext data.direction
  let det := ext (nativeDeterminantValue p q r)
  have aN : a≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have bN : b≠0 := (_root_.map_ne_zero ext).mpr (nz _ bn)
  have MN : M≠0 := (_root_.map_ne_zero ext).mpr (nz _ Mn)
  have Q₀n : Q₀≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have γN : γ≠0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
  have γ0 : ord x γ=0 := extended_constant_order x _
  have Un : U≠0 := (_root_.map_ne_zero ext).mpr data.direction_ne
  have dn : det≠0 := (_root_.map_ne_zero ext).mpr data.det_ne
  have y1p : (alphaY (C A.eta) B.num B.den).Separable := alphaY_separable B.coprime
  have y1n : Y₁≠0 := (_root_.map_ne_zero ext).mpr (nz _ y1p.ne_zero)
  have z1 : ord x Y₁≤1 := by
    change ord x (ext (planeMap (alphaY _ _ _)))≤1
    rw [extended_polynomial_order]
    exact_mod_cast rootMultiplicity_le_one_of_separable (y1p.map (f:=jK)) x
  let g := ext (planeMap A.G)
  let yf := ext (planeMap A.Y)
  let f₁ := ext A.layer.next
  let f₂ := ext B.next
  have fN : f₁≠0 := (_root_.map_ne_zero ext).mpr A.layer.next_ne
  have f₂n : f₂≠0 := (_root_.map_ne_zero ext).mpr B.next_ne
  have yp : A.Y.Separable := alphaY_separable A.layer.coprime
  have yn : yf≠0 := (_root_.map_ne_zero ext).mpr (nz _ yp.ne_zero)
  have qR : Q₀=f₁*g^2 := by
    have h : planeMap q=A.layer.next*(planeMap A.G)^2 := A.layer.wronskian
    simpa only [Q₀,f₁,g,map_mul,map_pow] using congrArg ext h
  have gn : g≠0 := fun z => Q₀n (by rw [qR,z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
  have qOrd := congrArg (ord x) qR
  rw [ord_mul x fN (pow_ne_zero _ gn),ord_pow x gn] at qOrd
  change ord x Q₀=ord x f₁+2*ord x g at qOrd
  have f₂R : f₁=f₂^2*Y₁ := by
    have h := B.factor
    simpa only [f₁,f₂,Y₁,map_mul,map_pow] using congrArg ext h
  have f₂Ord := congrArg (ord x) f₂R
  rw [ord_mul x (pow_ne_zero _ f₂n) y1n,ord_pow x f₂n] at f₂Ord
  change ord x f₁=2*ord x f₂+ord x Y₁ at f₂Ord
  have ab : a*b=M*(f₁^2*yf) := by
    have aa : planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*nativeBetaCoefficient D := by
      unfold nativeBetaCoefficient
      rw [mul_comm (planeMap Ndom),div_mul_cancel₀ _ (nz _ Mn),map_mul]
    rw [A.layer.factor] at aa
    have h : planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*(A.layer.next^2*planeMap A.Y) := aa
    simpa only [a,b,M,f₁,yf,map_mul,map_pow] using congrArg ext h
  have abO := congrArg (ord x) ab
  rw [ord_mul x aN bN,ord_mul x MN (mul_ne_zero (pow_ne_zero _ fN) yn),
    ord_mul x (pow_ne_zero _ fN) yn,ord_pow x fN] at abO
  change ord x a+ord x b=ord x M+(2*ord x f₁+ord x yf) at abO
  have slope : H=γ^4*a*M^3*Y₁*U^4 := by
    simpa only [H,γ,a,M,Y₁,U,map_mul,map_pow] using congrArg ext data.slope_eq
  let y := D.y j
  let V := ext (planeValue s+planeMap (C y))
  let P := ext (planeMap (p+q*C y))
  let J := ext (planeMap (r+q*(C y)^2))
  let cY := ext (planeMap (D.f1.eval (C y)))
  have Hform : H=a*V^4+b*V^2+cY := by
    simpa only [H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (slope_eval_shifted s y)
  have hn : H≠0 := slope.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero 4 γN) aN) (pow_ne_zero 3 MN)) y1n) (pow_ne_zero 4 Un)
  have me : ord x M=1 := square_polar_order_locator x ⟨j,ix⟩
  have hOrd := congrArg (ord x) slope
  rw [ord_mul x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γN) aN)
    (pow_ne_zero 3 MN)) y1n) (pow_ne_zero 4 Un),
    ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γN) aN) (pow_ne_zero 3 MN)) y1n,
    ord_mul x (mul_ne_zero (pow_ne_zero 4 γN) aN) (pow_ne_zero 3 MN),
    ord_mul x (pow_ne_zero 4 γN) aN,ord_pow x γN,ord_pow x MN,ord_pow x Un,γ0,me] at hOrd
  norm_num at hOrd
  have hOrd' : ord x H=ord x a+3+ord x Y₁+4*ord x U := by linarith only [hOrd]
  rw [me] at abO
  have o0 : -1≤ ord x f₁ := by
    have h := (A.factor_orders bn x).1
    have lo : squarePolarAllowance D x≤1 := by unfold squarePolarAllowance; split <;> decide
    change -squarePolarAllowance D x≤ ord x f₁ at h
    linarith only [h,lo]
  have poly0 (u : K[X]) : 0≤ ord x (ext (planeMap u)) := by rw [extended_polynomial_order]; positivity
  have y1 : ord x yf≤1 := by
    change ord x (ext (planeMap A.Y))≤1
    rw [extended_polynomial_order]
    exact_mod_cast rootMultiplicity_le_one_of_separable (yp.map (f:=jK)) x
  have c1 : cY=0 ∨ 1≤ ord x cY := by
    by_cases z : D.f1.eval (C y)=0
    · left
      simp only [cY,z,map_zero]
    · right
      have h := (le_rootMultiplicity_iff z).mpr (native_shifted_slope_contact j)
      change 2*D.k j-1≤(D.f1.eval (C y)).rootMultiplicity (BinaryIRSProfile.domain j) at h
      rw [one] at h
      unfold cY
      rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
      norm_num at h
      exact_mod_cast h
  obtain ⟨pd,qd,rd⟩ := shifted_square_derivatives p q r (C y) p2 q2 r2
  change rationalDerivative (a*cY)=P^2 at pd
  change rationalDerivative (a*b)=Q₀^2 at qd
  change rationalDerivative (b*cY)=J^2 at rd
  have dEq : M^2*det=P^2+Q₀*J := native_terminal_shifted_determinant p q r (C y)
  have lower := terminal_S_at_order_one x aN bN Q₀n MN dn hn Hform dEq me
    (poly0 _) (poly0 _) c1 pd qd rd
    (shifted_wronskian_product_regular s 2 1 q q2 (C y) x)
    (native_order_one_mixed_extension s j one p q r p2 q2 r2 x ix)
    (ord x f₁) (ord x g) (ord x yf) (ord x Y₁) (ord x f₂)
    o0 (poly0 _) (poly0 _) y1 z1 f₂Ord (by linarith only [abO]) qOrd hOrd'
  change -2≤ ord x (ext ((nativeDeterminantValue p q r)*data.direction))
  rwa [map_mul,ord_mul x dn Un]

theorem NativeAlphaData.TerminalData.order_three_S_order {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    {r : K[X]} (data : A.TerminalData B r)
   
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (j : I) (three : D.k j=3)
    (primitive : D.f0.map (evalRingHom (BinaryIRSProfile.domain j))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain j))≠0)
    (x : L) (ix : x=jK (BinaryIRSProfile.domain j)) :
    4≤ ord x (ext data.S) := by
  let Y₁ := alphaY (C A.eta) B.num B.den
  let gamma := ext (planeMap (C A.gamma))
  let a := ext (planeMap (D.gj 2))
  let M := ext (planeMap Ndom)
  let source := ext (planeMap Y₁)
  let S := ext data.S
  have gamman : gamma≠0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
  have an : a≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have mn : M≠0 := (_root_.map_ne_zero ext).mpr (nz _ Mn)
  have yn : source≠0 := (_root_.map_ne_zero ext).mpr (nz _ (alphaY_separable B.coprime).ne_zero)
  have sn : S≠0 := (_root_.map_ne_zero ext).mpr data.S_ne
  have me : ord x M=1 := square_polar_order_locator x ⟨j,ix⟩
  have a1 : ord x a=1 := by
    unfold a
    rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
    exact_mod_cast (order_three_fibre j three primitive).2.2.2
  have ga : ord x gamma=0 := extended_constant_order x _
  have y1 : ord x source≤1 := by
    unfold source
    rw [extended_polynomial_order]
    exact_mod_cast rootMultiplicity_le_one_of_separable ((alphaY_separable B.coprime).map (f:=jK)) x
  have res : ext (planeMap D.ResY)=gamma^4*M^11*a*source*S^4 := by
    simpa only [gamma,a,M,source,Y₁,S,map_mul,map_pow] using congrArg ext (data.resultant p2 q2 r2)
  have v := congrArg (ord x) res
  rw [ord_mul x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn)) an) yn)
      (pow_ne_zero 4 sn),
    ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn)) an) yn,
    ord_mul x (mul_ne_zero (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn)) an,
    ord_mul x (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn),ord_pow x gamman,ord_pow x mn,
    ord_pow x sn,me,a1,ga] at v
  change ord x (ext (planeMap D.ResY))=0+11+1+ord x source+4*ord x S at v
  simp only [zero_add,show (11:ℤ)+1=12 by decide] at v
  have lb : 29≤ ord x (ext (planeMap D.ResY)) := by
    have h := (le_rootMultiplicity_iff D.ResY_ne_zero).mpr (D.pow_dvd_ResY_U0 j)
    rw [three] at h
    rw [ix,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective]
    exact_mod_cast h
  change 4≤ ord x S
  have scalar (sv z rv : ℤ) (e : rv=12+z+4*sv) (lower : 29≤ rv) (hi : z≤1) : 4≤ sv := by
    omega
  exact scalar _ _ _ v lb y1


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
