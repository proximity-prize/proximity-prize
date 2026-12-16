import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaCompanion6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalCoreOrders6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalSLowerLocal6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstDeep6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondPlane6407
import Mathlib.Data.Nat.Find

-- Source unit NativeAlphaDerivativeCap6407.lean
section UnitOfNativeAlphaDerivativeCap6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5200

private theorem locator_source_degree {F : Type*} [Field F] [CharP F 2]
    (j : ℕ) (M low high d e source : F[X]) (en : e≠0)
    (small : 0< low.natDegree ∧ low.natDegree<2^j) (split : M=low+high^(2^j))
    (eq : source=M*e^(2^j)+d^(2^j)) :
    2^j*e.natDegree≤ source.natDegree := by
  let A := low*e^(2^j)
  let B := (d+high*e)^(2^j)
  have an : low≠0 := fun z => (Nat.ne_of_gt small.1) (by rw [z,natDegree_zero])
  have da : A.natDegree=low.natDegree+2^j*e.natDegree := by
    unfold A
    rw [natDegree_mul an (pow_ne_zero _ en),natDegree_pow]
  have db : B.natDegree=2^j*(d+high*e).natDegree := natDegree_pow _ _
  have form : source=A+B := by
    rw [eq,split]
    unfold A B
    rw [add_pow_char_pow _ _ 2 j,mul_pow]
    ring
  have diff : A.natDegree≠B.natDegree := by
    intro h
    have e := congrArg (fun n : ℕ => n%(2^j)) h
    rw [da,db,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small.2,Nat.mul_mod_right] at e
    exact (Nat.ne_of_gt small.1) e
  rw [form]
  rcases lt_or_gt_of_ne diff with h|h
  · rw [natDegree_add_eq_right_of_natDegree_lt h]
    omega
  · rw [natDegree_add_eq_left_of_natDegree_lt h]
    omega

/-- Sum the largest even integer at most each true numerator multiplicity. -/
theorem even_root_mass_le_derivative {F : Type*} [Field F] [CharP F 2]
    (a b : F[X]) (an : a≠0) (bn : b≠0) (dn : (a*b).derivative≠0) (S : Finset F) :
    (∑ x∈S,((a.rootMultiplicity x:ℤ)-(a.rootMultiplicity x:ℤ)%2))≤(a*b).derivative.natDegree := by
  have point (x : F) (_ : x∈S) :
      ((a.rootMultiplicity x:ℤ)-(a.rootMultiplicity x:ℤ)%2)≤
        ((a*b).derivative.rootMultiplicity x:ℤ) := by
    have d := (derivative_order_at_place x (a*b) (mul_ne_zero an bn) dn).1
    rw [rootMultiplicity_mul (mul_ne_zero an bn)] at d
    push_cast at d
    omega
  have d := sum_multiplicities_le_degree (a*b).derivative S
  have e : (∑ x∈S,((a*b).derivative.rootMultiplicity x:ℤ))≤(a*b).derivative.natDegree := by exact_mod_cast d
  exact (Finset.sum_le_sum point).trans e

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem second_ratio_derivative_cap (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (a e : K[X]) (gd : A.secondG B=a^(2^j)) (ed : B.den=e^(2^j)) :
    2*((2^j)*(a*e).derivative.natDegree)≤(alphaY (C A.eta) B.num B.den).natDegree := by
  let H := (2:ℕ)^j
  let Y₁ := alphaY (C A.eta) B.num B.den
  let source := (C A.gamma)^4*Y₁
  have en : e≠0 := fun z => B.den_ne (by rw [ed,z,zero_pow (by positivity)])
  have Y_ne : Y₁≠0 := (alphaY_separable (c:=C A.eta) B.coprime).ne_zero
  have sd : source.natDegree=Y₁.natDegree := by
    unfold source
    rw [natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
    omega
  have powEq : (2:ℕ)^(j+2)=H*4 := by
    unfold H
    rw [pow_add]
    rfl
  have eq : source=Ndom*e^(2^(j+2))+a^(2^(j+2)) := by
    have loc : Ndom*B.den^4=source+(A.secondG B)^4 := B.locator
    rw [gd,ed,←pow_mul,←pow_mul,←powEq] at loc
    linear_combination -loc-((a^(2^(j+2))))*CharTwo.two_eq_zero (R:=K[X])
  obtain ⟨low,high,lo,hi,lin,split⟩ := native_locator_power_split (j+2) (by omega)
  have cap := beta_level_derivative_cap (j+2) Ndom low high a e source ⟨lo,hi⟩ en lin split eq
  have ecap := locator_source_degree (j+2) Ndom low high a e source en ⟨lo,hi⟩ split eq
  let k := source.natDegree/(2^(j+2))
  have scale : (2:ℕ)^(j+2)=4*H := powEq.trans (mul_comm _ _)
  have a₁ : 4*(H*e.natDegree)≤ source.natDegree := by
    calc
      _ = (2^(j+2))*e.natDegree := by rw [scale,Nat.mul_assoc]
      _ ≤ _ := ecap
  have a₂ : 4*(H*k)≤ source.natDegree := by
    calc
      _ = (2^(j+2))*k := by rw [scale,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_div_le _ _
  have a₃ : H*(a*e).derivative.natDegree≤ H*e.natDegree+H*k := by
    have b := Nat.mul_le_mul_left H cap
    rw [Nat.mul_add] at b
    simpa only [k] using b
  change 2*(H*(a*e).derivative.natDegree)≤ Y₁.natDegree
  omega

/-- On actual algebraic-closure places, the even-rounded root mass of the
reduced numerator is bounded by the second source degree. -/
theorem second_ratio_even_root_cap (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (a e : K[X]) (an : a≠0) (en : e≠0) (df : (a*e).derivative≠0)
    (gd : A.secondG B=a^(2^j)) (ed : B.den=e^(2^j))
    (sites : Finset (AlgebraicClosure K)) :
    let f := algebraMap K (AlgebraicClosure K)
    2*((2^j:ℕ):ℤ)*(∑ x∈sites,(((a.map f).rootMultiplicity x:ℤ)-
      ((a.map f).rootMultiplicity x:ℤ)%2))≤(alphaY (C A.eta) B.num B.den).natDegree := by
  dsimp only
  let f := algebraMap K (AlgebraicClosure K)
  have a₀ := (Polynomial.map_ne_zero_iff f.injective).mpr an
  have e₀ := (Polynomial.map_ne_zero_iff f.injective).mpr en
  have diff : (a.map f*e.map f).derivative=((a*e).derivative).map f := by
    rw [←Polynomial.map_mul,derivative_map]
  have nz : (a.map f*e.map f).derivative≠0 := by
    rw [diff]
    exact (Polynomial.map_ne_zero_iff f.injective).mpr df
  have h := even_root_mass_le_derivative (a.map f) (e.map f) a₀ e₀ nz sites
  rw [diff,natDegree_map_eq_of_injective f.injective] at h
  have w := A.second_ratio_derivative_cap B j a e gd ed
  have q :
      2*((2^j:ℕ):ℤ)*((a*e).derivative.natDegree:ℤ)≤(alphaY (C A.eta) B.num B.den).natDegree := by
    exact_mod_cast (show 2*(2^j)*(a*e).derivative.natDegree≤(alphaY (C A.eta) B.num B.den).natDegree by
      rwa [Nat.mul_assoc])
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans q

end NativeAlphaData

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeAlphaDerivativeCap6407

-- Source unit NativeAlphaTerminalPlaneOrders6407.lean
section UnitOfNativeAlphaTerminalPlaneOrders6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 1700000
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

private theorem node_source_order (x : L) (γ : K) (γn : γ≠0) (d source G₀ : K[X])
    (sep : source.Separable) (Gn : G₀≠0)
    (loc : Ndom*d^4=(C γ)^4*source+G₀^4) (node : ord x (ext (planeMap Ndom))=1) :
    ord x (ext (planeMap source))=(if 0 < ord x (ext (planeMap G₀)) then 1 else 0) := by
  let μ := jK γ
  let yy := (source.map jK).eval x
  let gg := (G₀.map jK).eval x
  have μn : μ≠0 := (_root_.map_ne_zero jK).mpr γn
  have Mp : (Ndom.map jK).rootMultiplicity x=1 := by
    rw [extended_polynomial_order] at node
    exact_mod_cast node
  have mzero : (Ndom.map jK).eval x=0 :=
    (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr Mn)).mp (by omega)
  have h := congrArg (fun p : K[X] => (p.map jK).eval x) loc
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_C,
    eval_mul,eval_add,eval_pow,eval_C,mzero,zero_mul] at h
  change 0=μ^4*yy+gg^4 at h
  have Yhi := rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
  have YN := (sep.map (f:=jK)).ne_zero
  have Gmap := (Polynomial.map_ne_zero_iff (jK).injective).mpr Gn
  rw [extended_polynomial_order,extended_polynomial_order]
  by_cases z : gg=0
  · have yp : yy=0 := (mul_eq_zero.mp (by simpa only [z,zero_pow (by decide : (4:ℕ)≠0),add_zero] using h.symm)).resolve_left
      (pow_ne_zero _ μn)
    have yval := (rootMultiplicity_pos YN).mpr yp
    have gval := (rootMultiplicity_pos Gmap).mpr z
    rw [if_pos (by exact_mod_cast gval)]
    omega
  · have yp : yy≠0 := fun e => pow_ne_zero 4 z (by rw [e,mul_zero,zero_add] at h; exact h.symm)
    rw [rootMultiplicity_eq_zero yp,rootMultiplicity_eq_zero z,Nat.cast_zero,if_neg (by decide)]

theorem native_alpha_terminal_shifted_slope_eq {D : KerD45Data} (s : KerD45Syzygy D) (y : K) :
    let v := planeValue s+planeMap (C y)
    (D.f1.map planeMap).eval (planeValue s)=planeMap (D.gj 2)*v^4+
      planeMap (D.gj 1)*v^2+planeMap (D.f1.eval (C y)) := by
  rw [(mapped_native_contact_forms s).1,native_quartic_at_scalar]
  simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
  exact (quartic_translate_unchanged _ _ _ _ _).symm

theorem native_alpha_terminal_plane_orders_credit {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (data : A.TerminalData B r)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
    (cap : ∀ i,D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x : L) :
    ∃ (y : K) (e m : ℤ),
      let a := ord x (ext (planeMap (D.gj 2)))
      let h := ord x (ext (planeMap (D.gj 1)))-e
      let o := ord x (ext A.layer.next)
      let g := ord x (ext (planeMap A.G))
      let g₁ := ord x (ext (planeMap (A.secondG B)))
      let z := ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))
      let y₁ := ord x (ext (planeMap A.Y))
      let i := squarePolarAllowance D x
      let θ := ord x (ext (planeMap q))
      let ρ := ord x (ext R)
      let k := ord x (ext (nativeDeterminantValue p q r))
      let loss := -ord x (ext (nativeShiftedQuotient s q r))
      let piLimit := max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h))
      let V := ext (planeValue s+planeMap (C y))
      let cY := ext (planeMap (D.f1.eval (C y)))
      ((e=0 ∧ i=0) ∨ (e=1 ∧ i=0) ∨ (e=1 ∧ i=1)) ∧
      ord x (ext (planeMap Ndom))=e ∧
      0≤ a ∧ -i≤ h ∧ -i≤ o ∧ a+h=2*o+y₁ ∧ θ=o+2*g ∧
      0≤ m ∧ m+4*alphaThreeCredit D x≤2*θ ∧ 2*((m+1)/2)-2*i+4*alphaThreeCredit D x≤ k ∧
      loss≤ max 0 (2*m-θ)+2*i ∧
      (V=0 ∨ e-i-m≤ ord x V) ∧ (0< m→ V≠0 ∧ ord x V=e-i-m) ∧
      (cY=0 ∨ 3*(e-i)≤ ord x cY) ∧
      (z=0 ∨ z=1) ∧ (y₁=0 ∨ y₁=1) ∧ o=2*ord x (ext B.next)+z ∧
      ((m+1)/2>θ-m → θ-m-i-a=2*ρ) ∧
      min ((m+1)/2) (θ-m)-i≤ a+2*ρ ∧
      g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2≤ ord x (ext A.P) ∧
      (-piLimit≤ ord x (ext R^4+ext (planeMap Ndom)*ext T^4)) ∧
      (-(piLimit+1)≤4*ord x (ext T)) ∧
      (e=1 → y₁=(if 0< g then 1 else 0) ∧ z=(if 0< g₁ then 1 else 0)) := by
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
  have aN : a≠0 := (_root_.map_ne_zero ext).mpr (nz _ D.g2_ne_zero)
  have bN : b≠0 := (_root_.map_ne_zero ext).mpr (nz _ bn)
  have MN : M≠0 := (_root_.map_ne_zero ext).mpr (nz _ Mn)
  have Q₀n : Q₀≠0 := (_root_.map_ne_zero ext).mpr (nz _ qn)
  have fN : f₁≠0 := (_root_.map_ne_zero ext).mpr A.layer.next_ne
  have f₂n : f₂≠0 := (_root_.map_ne_zero ext).mpr B.next_ne
  have γN : γ≠0 := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
  have γ0 : ord x γ=0 := extended_constant_order x _
  have Rne : R₀≠0 := (_root_.map_ne_zero ext).mpr Rn
  have Tne : T₀≠0 := (_root_.map_ne_zero ext).mpr Tn
  have zdN : zd≠0 := (_root_.map_ne_zero ext).mpr (nz _ B.den_ne)
  have g₁n := (A.second_G_degree B bn width).1
  have G₁n : G₁≠0 := (_root_.map_ne_zero ext).mpr (nz _ g₁n)
  have Qn : ext A.Q≠0 := (_root_.map_ne_zero ext).mpr (A.second_Q_degree bn width).1
  have yp : A.Y.Separable := alphaY_separable A.layer.coprime
  have y1p : (alphaY (C A.eta) B.num B.den).Separable := alphaY_separable B.coprime
  have yn : yf≠0 := (_root_.map_ne_zero ext).mpr (nz _ yp.ne_zero)
  have y1n : Y₁≠0 := (_root_.map_ne_zero ext).mpr (nz _ y1p.ne_zero)
  have qR : Q₀=f₁*g^2 := by
    have h : planeMap q=A.layer.next*(planeMap A.G)^2 := A.layer.wronskian
    simpa only [Q₀,f₁,g,map_mul,map_pow] using congrArg ext h
  have gn : g≠0 := fun z => Q₀n (by rw [qR,z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
  have qOrd := congrArg (ord x) qR
  rw [ord_mul x fN (pow_ne_zero _ gn),ord_pow x gn] at qOrd
  change ord x Q₀=ord x f₁+2*ord x g at qOrd
  have q₁R : ext A.Q=f₂*G₁^2 := by
    have h : A.Q=B.next*(planeMap (A.secondG B))^2 := B.wronskian
    simpa only [f₂,G₁,map_mul,map_pow] using congrArg ext h
  have q₁Ord := congrArg (ord x) q₁R
  rw [ord_mul x f₂n (pow_ne_zero _ G₁n),ord_pow x G₁n] at q₁Ord
  change ord x (ext A.Q)=ord x f₂+2*ord x G₁ at q₁Ord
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
  have md : rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))) := by
    dsimp only [M]
    rw [rationalDerivative_extend,rationalDerivative_algebraMap,locator_structure.1]
  have Md : rationalDerivative M≠0 := md.symm ▸
    (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr locator_structure.2.1))
  have Md0 : ord x (rationalDerivative M)=0 := by rw [md,extended_constant_order]
  have Hnorm : H/a=M^3*R₀^4+M^4*T₀^4 := by
    simpa only [H,a,M,R₀,T₀,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
  have z0 (p : K[X]) : 0 ≤ ord x (ext (planeMap p)) := by rw [extended_polynomial_order]; positivity
  have aReg : 0 ≤ ord x a := z0 _
  have bo (P : K[X]) (sep : P.Separable) :
      ord x (ext (planeMap P))=0 ∨ ord x (ext (planeMap P))=1 := by
    rw [extended_polynomial_order]
    have h := rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
    omega
  obtain ⟨y,e,m,site,me,bh,m0,mθ,kC,uC,vO,pO,positive,aD,bD,cO⟩ :=
    native_alpha_shifted_plane_geometry_credit s p0 bn p q r qn p2 q2 r2 cap primitive x
  let V := ext (planeValue s+planeMap (C y))
  let P := ext (planeMap (p+q*C y))
  let cY := ext (planeMap (D.f1.eval (C y)))
  let h := ord x b-e
  let piBound := max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
  have Hform : H=a*V^4+b*V^2+cY := by
    simpa only [H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (native_alpha_terminal_shifted_slope_eq s y)
  obtain ⟨Wn,Wl,To⟩ := alpha_second_quartic_orders (a:=a) (b:=b) (c:=cY) (V:=V) (H:=H)
    (M:=M) (R:=R₀) (T:=T₀) x aN bN MN Tne Md Md0 Hnorm Hform e i m me vO cO
  obtain ⟨l₀,b₀,_⟩ := A.shifted_odd_plane_equations qn y
  have line : Q₀*V+P=M*a*(γ*R₀)^2 := by
    simpa only [Q₀,V,P,M,a,γ,R₀,map_add,map_mul,map_pow] using congrArg ext l₀
  have pO' : P=0 ∨ (m+1)/2+(e-i)≤ ord x P := by simpa only [add_sub_assoc] using pO
  have polar := alpha_polar_order_rows (a:=a) (p:=P) (q:=Q₀) (v:=V) (M:=M) (gamma:=γ) (R:=R₀)
    x aN Q₀n MN γN Rne γ0 line e i m me m0 (z0 q) vO pO' positive
  have sh : i ≤ e := by
    change (e=0 ∧ i=0) ∨ (e=1 ∧ i=0) ∨ (e=1 ∧ i=1) at site
    rcases site with h|h|h
    · rw [h.1,h.2] <;> decide
    · rw [h.1,h.2] <;> decide
    · rw [h.1,h.2] <;> decide
  have bd : rationalOdd (b*V)=rationalOdd (b*P/Q₀)+γ*M*R₀/g*ext A.P := by
    have e := congrArg ext b₀
    simp only [map_mul,map_add,map_div₀,←rationalOdd_extend] at e
    rw [mul_div_assoc b P Q₀]
    simpa only [b,V,P,Q₀,γ,M,R₀,g,map_add,map_mul,map_div₀] using e
  have payB (Pn : A.P≠0) :=
    alpha_middle_payer_order x bN Q₀n MN gn γN Rne ((_root_.map_ne_zero ext).mpr Pn) γ0 bd e i m me
      pO' bD
  have factor : α+h=2*ord x f₁+ord x yf := by
    rw [me] at abO
    unfold α h
    linarith only [abO]
  change 2*((m+1)/2)-2*i+4*alphaThreeCredit D x ≤ ord x (ext (nativeDeterminantValue p q r)) at kC
  have Pn : A.P≠0 := by
    intro z
    have exp := A.cross_eq B
    rw [z] at exp
    exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz _ data.cross_ne)) exp.symm
  have low := (A.factor_orders bn x).1
  refine ⟨y,e,m,site,me,aReg,bh,low,factor,qOrd,m0,mθ,kC,uC,vO,positive,cO,
    bo _ y1p,bo _ yp,f₂Ord,polar.2,polar.1,payB Pn,Wl,To,?_⟩
  intro en
  have order : ord x M=1 := me.trans en
  have loc₀ : Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4 := A.layer.locator
  have loc₁ : Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4 := B.locator
  exact ⟨node_source_order x A.gamma A.gamma_ne A.layer.den A.Y A.G yp
    (fun z => gn (by dsimp only [g]; rw [z,map_zero,map_zero])) loc₀ order,
    node_source_order x A.gamma A.gamma_ne B.den _ _ y1p g₁n loc₁ order⟩

theorem native_alpha_terminal_plane_orders {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (data : A.TerminalData B r)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
    (cap : ∀ i,D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x : L) :
    ∃ (y : K) (e m : ℤ),
      let a := ord x (ext (planeMap (D.gj 2)))
      let h := ord x (ext (planeMap (D.gj 1)))-e
      let o := ord x (ext A.layer.next)
      let g := ord x (ext (planeMap A.G))
      let g₁ := ord x (ext (planeMap (A.secondG B)))
      let z := ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))
      let y₁ := ord x (ext (planeMap A.Y))
      let i := squarePolarAllowance D x
      let θ := ord x (ext (planeMap q))
      let ρ := ord x (ext R)
      let k := ord x (ext (nativeDeterminantValue p q r))
      let loss := -ord x (ext (nativeShiftedQuotient s q r))
      let piLimit := max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h))
      let V := ext (planeValue s+planeMap (C y))
      let cY := ext (planeMap (D.f1.eval (C y)))
      ((e=0 ∧ i=0) ∨ (e=1 ∧ i=0) ∨ (e=1 ∧ i=1)) ∧
      ord x (ext (planeMap Ndom))=e ∧
      0≤ a ∧ -i≤ h ∧ -i≤ o ∧ a+h=2*o+y₁ ∧ θ=o+2*g ∧
      0≤ m ∧ m≤2*θ ∧ 2*((m+1)/2)-2*i+4*alphaThreeCredit D x≤ k ∧
      loss≤ max 0 (2*m-θ)+2*i ∧
      (V=0 ∨ e-i-m≤ ord x V) ∧ (0< m→ V≠0 ∧ ord x V=e-i-m) ∧
      (cY=0 ∨ 3*(e-i)≤ ord x cY) ∧
      (z=0 ∨ z=1) ∧ (y₁=0 ∨ y₁=1) ∧ o=2*ord x (ext B.next)+z ∧
      ((m+1)/2>θ-m → θ-m-i-a=2*ρ) ∧
      min ((m+1)/2) (θ-m)-i≤ a+2*ρ ∧
      g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2≤ ord x (ext A.P) ∧
      (-piLimit≤ ord x (ext R^4+ext (planeMap Ndom)*ext T^4)) ∧
      (-(piLimit+1)≤4*ord x (ext T)) ∧
      (e=1 → y₁=(if 0< g then 1 else 0) ∧ z=(if 0< g₁ then 1 else 0)) := by
  obtain ⟨y,e,m,site,me,aReg,bh,ol,factor,qOrd,m0,mθ,rest⟩ :=
    native_alpha_terminal_plane_orders_credit A B p0 bn qn r p2 q2 r2 Rn Tn data norm width cap primitive x
  have c0 : 0 ≤ alphaThreeCredit D x := by unfold alphaThreeCredit; split <;> decide
  exact ⟨y,e,m,site,me,aReg,bh,ol,factor,qOrd,m0,by linarith only [mθ,c0],rest⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeAlphaTerminalPlaneOrders6407

-- Source unit NativeAlphaSecondPowers6407.lean
section UnitOfNativeAlphaSecondPowers6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem second_G_reduced (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) :
    IsCoprime (A.secondG B) B.den := by
  obtain ⟨u,v,h⟩ := B.coprime
  let inv := C A.gamma⁻¹
  have unit : inv*C A.gamma=1 := by
    unfold inv
    rw [←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
  refine ⟨u*inv,v-u*inv*A.nu,?_⟩
  unfold secondG alphaG
  calc
    _ = u*(inv*C A.gamma)*B.num+v*B.den := by ring
    _ = _ := by rw [unit,mul_one,h]

/-- The maximal power of the actual second ratio. The degree difference
gives the finite bound on the exponent, and the terminal derivative is
nonzero by maximality. -/
theorem second_exact_level (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (bn : D.gj 1≠0) (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000) :
    ∃ j : ℕ, ∃ a e : K[X], j≤19 ∧ a≠0 ∧ e≠0 ∧ IsCoprime a e ∧
      A.secondG B=a^(2^j) ∧ B.den=e^(2^j) ∧ (a*e).derivative≠0 := by
  obtain ⟨gn,gd⟩ := A.second_G_degree B bn width
  let Level (j : ℕ) : Prop := ∃ a e : K[X], A.secondG B=a^(2^j) ∧ B.den=e^(2^j)
  have base : Level 0 := ⟨A.secondG B,B.den,by simp⟩
  have bound (j : ℕ) (h : Level j) : j≤19 := by
    obtain ⟨a,e,h₁,h₂⟩ := h
    have deg := gd
    rw [h₁,h₂,natDegree_pow a (2^j),natDegree_pow e (2^j)] at deg
    have dvd := Nat.dvd_sub (dvd_mul_right (2^j) a.natDegree) (dvd_mul_right (2^j) e.natDegree)
    rw [show (2:ℕ)^j*a.natDegree-(2:ℕ)^j*e.natDegree=524288 by omega] at dvd
    have le : (2:ℕ)^j≤2^19 := Nat.le_of_dvd (by decide : 0<524288) dvd
    by_contra! late
    exact (not_le_of_gt (pow_lt_pow_right₀ (by decide : (1:ℕ)<2) late)) le
  let j := Nat.findGreatest Level 19
  have jh : j≤19 := Nat.findGreatest_le _
  obtain ⟨a,e,h₁,h₂⟩ : Level j := Nat.findGreatest_spec (by decide : 0≤19) base
  have hp : 0<(2:ℕ)^j := by positivity
  have an : a≠0 := fun z => gn (by rw [h₁,z,zero_pow (Nat.ne_of_gt hp)])
  have en : e≠0 := fun z => B.den_ne (by rw [h₂,z,zero_pow (Nat.ne_of_gt hp)])
  have ad : a∣A.secondG B := by rw [h₁]; simpa only [pow_one] using pow_dvd_pow a hp
  have ed : e∣B.den := by rw [h₂]; simpa only [pow_one] using pow_dvd_pow e hp
  have cop := ((A.second_G_reduced B).of_isCoprime_of_dvd_left ad).of_isCoprime_of_dvd_right ed
  refine ⟨j,a,e,jh,an,en,cop,h₁,h₂,?_⟩
  intro z
  obtain ⟨az,ez⟩ := (derivative_mul_zero_iff_coprime cop).mp z
  obtain ⟨a',aR⟩ := (derivative_eq_zero_iff_sq _).mp az
  obtain ⟨e',eR⟩ := (derivative_eq_zero_iff_sq _).mp ez
  have next : Level (j+1) := by
    refine ⟨a',e',?_,?_⟩
    · rw [h₁,aR,←pow_mul,pow_succ,Nat.mul_comm 2]
    · rw [h₂,eR,←pow_mul,pow_succ,Nat.mul_comm 2]
  have h := Nat.le_findGreatest (bound _ next) next
  change j+1≤ j at h
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
end UnitOfNativeAlphaSecondPowers6407

-- Source unit NativeAlphaTerminalPowerOrders6407.lean
section UnitOfNativeAlphaTerminalPowerOrders6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 580000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

noncomputable def terminalDerivativeCharge (j : ℕ) (a : K[X]) (x : L) : ℤ :=
  ((2^j:ℕ):ℤ)*(((a.map jK).rootMultiplicity x:ℤ)-((a.map jK).rootMultiplicity x:ℤ)%2)

private theorem pow_ord_extended (a : K[X]) (an : a≠0) (j : ℕ) (x : L) :
    ord x (ext (planeMap (a^(2^j))))=((2^j:ℕ):ℤ)*(ord x (ext (planeMap a))) := by
  have non : ext (planeMap a)≠0 := (_root_.map_ne_zero ext).mpr
    ((_root_.map_ne_zero_iff planeMap (IsFractionRing.injective K[X] E)).mpr an)
  rw [map_pow,map_pow,ord_pow x non]

theorem terminal_power_order (j : ℕ) (a : K[X]) (an : a≠0) (x : L) :
    let H := ((2^j:ℕ):ℤ)
    let g := ord x (ext (planeMap (a^(2^j))))
    let charge := terminalDerivativeCharge j a x
    0≤ g ∧ g%H=0 ∧ charge=H*(g/H-(g/H)%2) ∧
      0≤ charge ∧ g-H≤ charge ∧ (g≤0 ∨ H≤ g) ∧ (g≤ H ∨ 2*H≤ g) := by
  let H : ℤ := ((2^j:ℕ):ℤ)
  let n : ℤ := (a.map jK).rootMultiplicity x
  have hn : 0≤ n := by positivity
  have hp : 0< H := by positivity
  have g : ord x (ext (planeMap (a^(2^j))))=H*n := by
    rw [pow_ord_extended a an,extended_polynomial_order]
  change 0≤ ord x (ext (planeMap (a^(2^j)))) ∧
    ord x (ext (planeMap (a^(2^j))))%H=0 ∧
    terminalDerivativeCharge j a x=H*(ord x (ext (planeMap (a^(2^j))))/H-
      (ord x (ext (planeMap (a^(2^j))))/H)%2) ∧ _
  rw [g]
  have div : H*n/H=n := Int.mul_ediv_cancel_left _ (ne_of_gt hp)
  have mod : (H*n)%H=0 := by rw [Int.mul_emod_right]
  have e0 : 0≤ n-n%2 := by omega
  have e1 : n-1≤ n-n%2 := by omega
  refine ⟨mul_nonneg hp.le hn,mod,?_,mul_nonneg hp.le e0,?_,?_,?_⟩
  · rw [div]
    rfl
  · have b := mul_le_mul_of_nonneg_left e1 hp.le
    change H*n-H≤ H*(n-n%2)
    linarith only [b]
  · rcases eq_or_lt_of_le hn with e|e
    · left
      rw [←e,mul_zero]
    · right
      have h : 1≤ n := by omega
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h hp.le
  · by_cases h : n≤1
    · left
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h hp.le
    · right
      have e : 2≤ n := by omega
      simpa only [mul_comm H (2:ℤ)] using mul_le_mul_of_nonneg_left e hp.le

theorem terminal_power_multiple (j k : ℕ) (level : k≤ j) (a : K[X])
    (an : a≠0) (x : L) :
    ord x (ext (planeMap (a^(2^j))))%((2^k:ℕ):ℤ)=0 := by
  have e : (2:ℕ)^j=2^k*2^(j-k) := by
    rw [←pow_add,Nat.add_sub_of_le level]
  have w : ((2^j:ℕ):ℤ)=((2^k:ℕ):ℤ)*((2^(j-k):ℕ):ℤ) := by
    exact_mod_cast e
  rw [pow_ord_extended a an,w,mul_assoc,Int.mul_emod_right]

theorem terminal_small_power_charge (j : ℕ) (level : j=3 ∨ j=4)
    (a : K[X]) (an : a≠0) (x : L) :
    let g := ord x (ext (planeMap (a^(2^j))))
    let charge := terminalDerivativeCharge j a x
    g%8=0 ∧ 0≤ charge ∧ g-16≤ charge ∧ (g%16≠0→ g-8≤ charge) := by
  have orders := terminal_power_order j a an x
  have h8 := terminal_power_multiple j 3 (by omega) a an x
  have lower := orders.2.2.2.2.1
  dsimp only
  refine ⟨h8,orders.2.2.2.1,?_,?_⟩
  · rcases level with e|e
    · subst j
      change ord x (ext (planeMap (a^8)))-8≤ terminalDerivativeCharge 3 a x at lower
      change ord x (ext (planeMap (a^8)))-16≤ terminalDerivativeCharge 3 a x
      linarith only [lower]
    · subst j
      exact lower
  · intro nd
    rcases level with e|e
    · subst j
      exact lower
    · subst j
      exact (nd orders.2.1).elim

theorem terminal_power_ratio_gap (j : ℕ) (level : 4≤ j) (az z : ℤ)
    (p : az=((2^(j-4):ℕ):ℤ)*z) :
    16*az≤5*((2^j:ℕ):ℤ) ∨ 6*((2^j:ℕ):ℤ)≤16*az := by
  have e : (2:ℕ)^j=16*2^(j-4) := by
    rw [←show (2:ℕ)^4=16 by decide,←pow_add,Nat.add_sub_of_le level]
  have w : ((2^j:ℕ):ℤ)=16*((2^(j-4):ℕ):ℤ) := by exact_mod_cast e
  have pos : 0≤16*((2^(j-4):ℕ):ℤ) := by positivity
  by_cases h : z≤5
  · left
    rw [p,w]
    calc
      _ = (16*((2^(j-4):ℕ):ℤ))*z := by ring
      _ ≤ (16*((2^(j-4):ℕ):ℤ))*5 := mul_le_mul_of_nonneg_left h pos
      _ = _ := by ring
  · right
    rw [p,w]
    calc
      _ = (16*((2^(j-4):ℕ):ℤ))*6 := by ring
      _ ≤ (16*((2^(j-4):ℕ):ℤ))*z := mul_le_mul_of_nonneg_left (by omega) pos
      _ = _ := by ring


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeAlphaTerminalPowerOrders6407
