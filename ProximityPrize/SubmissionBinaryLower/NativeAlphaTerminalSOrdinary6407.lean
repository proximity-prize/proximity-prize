import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalDegrees6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalOrderOne6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondPlaneGeometry6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative B6407TerminalCompanion
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 180000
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

private theorem terminal_ordinary_payer (a e i p : ℤ) (a0 : 0≤a)
    (site : (e=0 ∧ i=0) ∨ (e=1 ∧ i=0) ∨ (e=1 ∧ i=1))
    (bound : (a+3*(e-i))/2≤p) : a/2+2*(e-i)≤2*p := by
  rcases site with s|s|s <;> omega

private theorem terminal_ordinary_pole (m i c k : ℤ) (c0 : 0≤c)
    (bound : 2*((m+1)/2)-2*i+4*c≤k) : m≤k+2*i := by omega

theorem NativeAlphaData.TerminalData.ordinary_S_order {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    {r : K[X]} (data : A.TerminalData B r)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Tn : T≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (cap : ∀ i,D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x : L) :
    -3*squarePolarAllowance D x≤ord x (ext data.S) := by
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
  let R₀ := ext R
  let T₀ := ext T
  let W := R₀^4+M*T₀^4
  let zd := ext (planeMap B.den)
  let U := ext data.direction
  let det := ext (nativeDeterminantValue p q r)
  have aN : a≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have bN : b≠0 := (_root_.map_ne_zero ext).mpr (nz _ bn)
  have MN : M≠0 := (_root_.map_ne_zero ext).mpr (nz _ Mn)
  have Q₀n : Q₀≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have γN : γ≠0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
  have γ0 : ord x γ=0 := extended_constant_order x _
  have Tne : T₀≠0 := (_root_.map_ne_zero ext).mpr Tn
  have Un : U≠0 := (_root_.map_ne_zero ext).mpr data.direction_ne
  have dn : det≠0 := (_root_.map_ne_zero ext).mpr data.det_ne
  have y1p : (alphaY (C A.eta) B.num B.den).Separable := alphaY_separable B.coprime
  have y1n : Y₁≠0 := (_root_.map_ne_zero ext).mpr (nz _ y1p.ne_zero)
  have z1 : ord x Y₁≤1 := by
    change ord x (ext (planeMap (alphaY _ _ _)))≤1
    rw [extended_polynomial_order]
    exact_mod_cast rootMultiplicity_le_one_of_separable (y1p.map (f:=jK)) x
  have md : rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))) := by
    dsimp only [M]
    rw [rationalDerivative_extend,rationalDerivative_algebraMap,locator_structure.1]
  have Md : rationalDerivative M≠0 := md.symm ▸
    (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
  have Md0 : ord x (rationalDerivative M)=0 := by rw [md,extended_constant_order]
  have Hnorm : H/a=M^3*R₀^4+M^4*T₀^4 := by
    simpa only [H,a,M,R₀,T₀,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
  have slope : H=γ^4*a*M^3*Y₁*U^4 := by
    simpa only [H,γ,a,M,Y₁,U,map_mul,map_pow] using congrArg ext data.slope_eq
  have weq : W=γ^4*Y₁*U^4 := by
    apply mul_left_cancel₀ (mul_ne_zero aN (pow_ne_zero 3 MN))
    have hv := (div_eq_iff aN).mp Hnorm
    unfold W
    linear_combination -hv+slope
  have wOrd : ord x W=ord x Y₁+4*ord x U := by
    rw [weq,ord_mul x (mul_ne_zero (pow_ne_zero 4 γN) y1n) (pow_ne_zero 4 Un),
      ord_mul x (pow_ne_zero 4 γN) y1n,ord_pow x γN,ord_pow x Un,γ0]
    ring
  obtain ⟨y,e,m,site,me,bh,m0,mθ,kC,uC,vO,pO,positive,aD,bD,cO⟩ :=
    native_alpha_shifted_plane_geometry s p0 bn p q r qn p2 q2 r2 cap primitive x
  let V := ext (planeValue s+planeMap (C y))
  let P := ext (planeMap (p+q*C y))
  let J := ext (planeMap (r+q*(C y)^2))
  let cY := ext (planeMap (D.f1.eval (C y)))
  let h := ord x b-e
  have Hform : H=a*V^4+b*V^2+cY := by
    simpa only [H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (slope_eval_shifted s y)
  obtain ⟨_,Wl,_⟩ := alpha_second_quartic_orders (a:=a) (b:=b) (c:=cY) (V:=V) (H:=H)
    (M:=M) (R:=R₀) (T:=T₀) x aN bN MN Tne Md Md0 Hnorm Hform e i m me vO cO
  change (e=0 ∧ i=0) ∨ (e=1 ∧ i=0) ∨ (e=1 ∧ i=1) at site
  have e0 : 0≤e := by rcases site with s|s|s <;> rw [s.1] <;> decide
  have i0 : i=0 ∨ i=1 := by
    rcases site with s|s|s
    · exact Or.inl s.2
    · exact Or.inl s.2
    · exact Or.inr s.2
  have ie : i≤e := by rcases site with s|s|s <;> rw [s.1,s.2] <;> decide
  have c0 : 0≤c := by unfold c alphaThreeCredit; split <;> decide
  have α0 : 0≤α := by unfold α a; rw [extended_polynomial_order]; positivity
  have ⟨pd,qd,rd⟩ := shifted_square_derivatives p q r (C y) p2 q2 r2
  change rationalDerivative (a*cY)=P^2 at pd
  change rationalDerivative (a*b)=Q₀^2 at qd
  change rationalDerivative (b*cY)=J^2 at rd
  have pC : P=0 ∨ (α+3*(e-i))/2≤ord x P := by
    apply terminal_wronskian_order_bound x pd
    by_cases z : cY=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x aN z]
    have cz := cO.resolve_left z
    exact Or.inr (by change _≤α+_; linarith only [cz])
  have qC : (α+e-i)/2≤ord x Q₀ :=
    (terminal_wronskian_order_bound x qd (α+e-i)
      (Or.inr (by rw [ord_mul x aN bN]; change _≤α+_; linarith only [bh]))).resolve_left Q₀n
  have rC : J=0 ∨ 2*(e-i)≤ord x J := by
    have aux := terminal_wronskian_order_bound x rd (4*(e-i)) (by
      by_cases z : cY=0
      · exact Or.inl (by rw [z,mul_zero])
      rw [ord_mul x bN z]
      have cz := cO.resolve_left z
      exact Or.inr (by linarith only [cz,bh]))
    simpa only [show (4*(e-i))/2=2*(e-i) by omega] using aux
  have dEq : M^2*det=P^2+Q₀*J := native_terminal_shifted_determinant p q r (C y)
  have kL := terminal_determinant_order_lower x Q₀n MN dn dEq (α/2+2*(e-i))
    (pC.imp_right (terminal_ordinary_payer α e i _ α0 site))
    (rC.imp_right (fun rO => by
      have le : α≤α+e-i := by linarith only [ie]
      have qb : α/2≤ord x Q₀ := (Int.ediv_le_ediv (by decide : (0:ℤ)<2) le).trans qC
      linarith only [qb,rO]))
  rw [me] at kL
  change 2*((m+1)/2)-2*i+4*c≤ord x det at kC
  rw [wOrd] at Wl
  have lower := terminal_S_ordinary_budget α h m (ord x det) (ord x U) (ord x Y₁) e i
    i0 e0 m0 bh (terminal_ordinary_pole m i c (ord x det) c0 kC) (by linarith only [kL]) z1 Wl
  change -3*i≤ord x (ext ((nativeDeterminantValue p q r)*data.direction))
  rw [map_mul,ord_mul x dn Un]
  exact lower


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
