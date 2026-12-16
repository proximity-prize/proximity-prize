import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalData6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaSecondInfinity6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralTPoleLocal6407

-- Source unit NativeAlphaTerminalDegrees6407.lean
section UnitOfNativeAlphaTerminalDegrees6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5900

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T} {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem TerminalData.det_ne (d : TerminalData A B r) :
    nativeDeterminantValue p q r≠0 :=
  d.det.symm ▸ pow_ne_zero _ d.root_ne

theorem TerminalData.S_ne (d : TerminalData A B r) : d.S≠0 := mul_ne_zero d.det_ne d.direction_ne

theorem TerminalData.direction_degrees (d : TerminalData A B r) (bn : D.gj 1≠0)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<471100) :
    let k := spatialDegree (nativeDeterminantValue p q r)
    let fo := spatialDegree (rationalOdd A.layer.next)
    let d₂ := spatialDegree B.next
    spatialDegree d.S=k+spatialDegree d.direction ∧
      2*spatialDegree d.S=2*k+2*spatialDegree R-1048576-fo+d₂ := by
  let k := nativeDeterminantValue p q r
  let z := planeMap (A.secondG B)
  have zN := nz _ d.secondG_ne
  have gDegree := (A.second_G_degree B bn width).2
  have rDegree := congrArg spatialDegree d.R_eq
  rw [spatialDegree_mul zN d.direction_ne,spatialDegree_algebraMap,gDegree] at rDegree
  have foEq := congrArg spatialDegree B.odd_eq
  have dN := nz _ B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ dN),spatialDegree_pow dN,spatialDegree_algebraMap] at foEq
  have Sdeg : spatialDegree d.S=spatialDegree k+spatialDegree d.direction :=
    spatialDegree_mul d.det_ne d.direction_ne
  refine ⟨Sdeg,?_⟩
  rw [Sdeg]
  push_cast at rDegree foEq
  change 2*(spatialDegree k+spatialDegree d.direction)=
    2*spatialDegree k+2*spatialDegree R-1048576-spatialDegree (rationalOdd A.layer.next)+spatialDegree B.next
  linarith only [rDegree,foEq]

/-- Exact signed infinity degrees of the actual terminal determinant,
denominator factor and shifted resultant. -/
theorem TerminalData.signed_degree_rows (d : TerminalData A B r) (bn : D.gj 1≠0) (qn : q≠0)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<471100) :
    let k := spatialDegree (nativeDeterminantValue p q r)
    let e := spatialDegree (planeMap q*nativeShiftedQuotient s q r)
    let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
    let d₁ := spatialDegree A.layer.next
    let d₂ := spatialDegree B.next
    let dp := spatialDegree A.P
    e=1048576+φ+d₁+dp-d₂+2*spatialDegree d.S-2*k ∧
      2*spatialDegree (A.terminalD B)=dp+d₂ ∧
      k=2*spatialDegree A.terminalK := by
  let W := planeMap (A.cross B)
  let g := planeMap (C A.gamma)
  let pG := planeMap A.G
  let E₀ := planeMap q*nativeShiftedQuotient s q r
  let k := nativeDeterminantValue p q r
  have Wn := nz _ d.cross_ne
  have gn := nz _ (C_ne_zero.mpr A.gamma_ne)
  have qN := nz _ qn
  have qeq : planeMap q=A.layer.next*pG^2 := A.layer.wronskian
  have Gn : pG≠0 := fun z => qN (by rw [qeq,z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
  have phiN : A.phi≠0 := d.phi_eq.symm ▸ mul_ne_zero (mul_ne_zero gn Wn) d.direction_ne
  have pdeg := congrArg spatialDegree (A.cross_eq B)
  change spatialDegree A.P=spatialDegree (B.next*W^2) at pdeg
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ Wn),spatialDegree_pow Wn] at pdeg
  have gdeg : spatialDegree g=0 := by dsimp only [g]; rw [spatialDegree_algebraMap,natDegree_C,Nat.cast_zero]
  have pGdeg : spatialDegree pG=524288+(A.layer.den.natDegree:ℤ) := by
    dsimp only [pG]
    rw [spatialDegree_algebraMap,A.G_degree bn qn q2 width]
    push_cast
    ring
  have phideg := congrArg spatialDegree d.phi_eq
  change spatialDegree A.phi=spatialDegree (g*W*d.direction) at phideg
  rw [spatialDegree_mul (mul_ne_zero gn Wn) d.direction_ne,spatialDegree_mul gn Wn,gdeg,zero_add] at phideg
  have edeg := congrArg spatialDegree d.E_eq
  change spatialDegree E₀=spatialDegree ((A.layer.next*pG*A.phi)^2) at edeg
  rw [spatialDegree_pow (mul_ne_zero (mul_ne_zero A.layer.next_ne Gn) phiN),
    spatialDegree_mul (mul_ne_zero A.layer.next_ne Gn) phiN,spatialDegree_mul A.layer.next_ne Gn,pGdeg] at edeg
  have odddeg := congrArg spatialDegree A.layer.odd_eq
  have yn := nz _ A.layer.den_ne
  rw [spatialDegree_mul A.layer.next_ne (pow_ne_zero _ yn),spatialDegree_pow yn,spatialDegree_algebraMap] at odddeg
  have kdeg := congrArg spatialDegree d.det
  rw [spatialDegree_pow d.root_ne] at kdeg
  have Ddeg : spatialDegree (A.terminalD B)=spatialDegree B.next+spatialDegree W := by
    unfold terminalD terminalCross
    rw [spatialDegree_mul B.next_ne (mul_ne_zero gn Wn),spatialDegree_mul gn Wn,gdeg,zero_add]
  have Sdeg : spatialDegree d.S=spatialDegree k+spatialDegree d.direction :=
    spatialDegree_mul d.det_ne d.direction_ne
  refine ⟨?_,?_,?_⟩
  · change spatialDegree E₀=1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))+
      spatialDegree A.layer.next+spatialDegree A.P-spatialDegree B.next+2*spatialDegree d.S-2*spatialDegree k
    push_cast at edeg pdeg odddeg
    linarith only [edeg,phideg,pdeg,odddeg,Sdeg]
  · rw [Ddeg]
    push_cast at pdeg
    linarith only [pdeg]
  · push_cast at kdeg
    exact kdeg

theorem TerminalData.resultant_degree_cap (d : TerminalData A B r)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative) :
    ((D.gj 2).natDegree:ℤ)+spatialDegree A.layer.next-2*spatialDegree B.next+
      4*spatialDegree d.S+2097176≤9*((D.W_F:ℤ)-5242874) := by
  let Y₁ := alphaY (C A.eta) B.num B.den
  have un : planeMap Y₁≠0 := nz _ (alphaY_separable B.coprime).ne_zero
  have an := nz _ D.g2_ne_zero
  have mn : planeMap Ndom≠0 := nz _ (fun z => by
    have l := locator_degree
    rw [z,natDegree_zero] at l
    omega)
  have gn := nz _ (C_ne_zero.mpr A.gamma_ne)
  have hn : 5242874≤ D.W_F := by
    have h := D.hWF_lo
    change 5242875≤ D.W_F+1 at h
    omega
  have yd := congrArg spatialDegree B.factor
  change spatialDegree A.layer.next=spatialDegree (B.next^2*planeMap Y₁) at yd
  rw [spatialDegree_mul (pow_ne_zero 2 B.next_ne) un,spatialDegree_pow B.next_ne,
    spatialDegree_algebraMap] at yd
  have eq := congrArg spatialDegree (d.resultant p2 q2 r2)
  change spatialDegree (planeMap D.ResY)=spatialDegree
    ((planeMap (C A.gamma))^4*(planeMap Ndom)^11*planeMap (D.gj 2)*planeMap Y₁*d.S^4) at eq
  rw [spatialDegree_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero 4 gn) (pow_ne_zero 11 mn)) an) un) (pow_ne_zero 4 d.S_ne),
    spatialDegree_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gn) (pow_ne_zero 11 mn)) an) un,
    spatialDegree_mul (mul_ne_zero (pow_ne_zero 4 gn) (pow_ne_zero 11 mn)) an,
    spatialDegree_mul (pow_ne_zero 4 gn) (pow_ne_zero 11 mn),
    spatialDegree_pow gn,spatialDegree_pow mn,spatialDegree_pow d.S_ne,
    spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,locator_degree] at eq
  have rp := D.natDegree_ResY_le
  change D.ResY.natDegree≤9*D.W_F-26214375+5 at rp
  push_cast at yd eq
  omega


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
end UnitOfNativeAlphaTerminalDegrees6407

-- Source unit NativeAlphaSecondQuarticOrder6407.lean
section UnitOfNativeAlphaSecondQuarticOrder6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5700

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

private theorem three_orders (x : F) {u v w : E} (n : ℤ) (hn : u+v+w≠0)
    (a : u=0 ∨ n ≤ ord x u) (b : v=0 ∨ n ≤ ord x v) (c : w=0 ∨ n ≤ ord x w) :
    n ≤ ord x (u+v+w) := by
  by_cases z : u+v=0
  · rw [z,zero_add] at hn ⊢
    exact c.resolve_left hn
  have h := general_ord_add_lower x z a b
  rw [min_self] at h
  simpa only [min_self] using general_ord_add_lower x hn (Or.inr h) c

/-- Finite quartic bound for the second-layer companion. The shift
e−i is one at high nodes and zero at exterior or low points. -/
theorem alpha_second_quartic_orders (x : F) {a b c V H M R T : E}
    (an : a≠0) (bn : b≠0) (Mn : M≠0) (Tn : T≠0)
    (Md : rationalDerivative M≠0) (Md0 : ord x (rationalDerivative M)=0)
    (norm : H/a=M^3*R^4+M^4*T^4) (line : H=a*V^4+b*V^2+c)
    (e i m : ℤ) (me : ord x M=e)
    (vO : V=0 ∨ e-i-m ≤ ord x V) (cO : c=0 ∨ 3*(e-i) ≤ ord x c) :
    let α := ord x a
    let h := ord x b-e
    let piBound := max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
    let W := R^4+M*T^4
    W≠0 ∧ -piBound ≤ ord x W ∧ -(piBound+1) ≤ 4*ord x T := by
  let α := ord x a
  let h := ord x b-e
  let piBound := max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
  let W := R^4+M*T^4
  let n := α+3*e-piBound
  obtain ⟨Hn,TH⟩ := general_quartic_T_upper_order x an Mn Tn Md Md0 norm
  rw [me] at TH
  have b₁ : α+3*i ≤ piBound := le_max_left _ _
  have b₂ : 4*m+4*i-e ≤ piBound := (le_max_left _ _).trans (le_max_right _ _)
  have b₃ : 2*m+α+2*i-h ≤ piBound := (le_max_right _ _).trans (le_max_right _ _)
  have aV : a*V^4=0 ∨ n ≤ ord x (a*V^4) := by
    by_cases z : V=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (4:ℕ)≠0),mul_zero])
    rw [ord_mul x an (pow_ne_zero _ z),ord_pow x z]
    have vBound := vO.resolve_left z
    right
    change n ≤ α+4*ord x V
    unfold n
    linarith only [vBound,b₂]
  have bV : b*V^2=0 ∨ n ≤ ord x (b*V^2) := by
    by_cases z : V=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
    rw [ord_mul x bn (pow_ne_zero _ z),ord_pow x z]
    have vBound := vO.resolve_left z
    right
    have bh : ord x b=h+e := by unfold h; ring
    change n ≤ ord x b+2*ord x V
    unfold n
    linarith only [vBound,b₃,bh]
  have c' : c=0 ∨ n ≤ ord x c := cO.imp_right (by
    intro h
    unfold n
    linarith only [b₁,h])
  have low := three_orders x n (line ▸ Hn) aV bV c'
  rw [←line] at low
  have form : H/a=M^3*W := by unfold W; rw [norm]; ring
  have Wn : W≠0 := fun z => div_ne_zero Hn an (by rw [form,z,mul_zero])
  have hb := congrArg (ord x) form
  rw [ord_div x Hn an,ord_mul x (pow_ne_zero _ Mn) Wn,ord_pow x Mn,me] at hb
  change ord x H-α=3*e+ord x W at hb
  refine ⟨Wn,?_,?_⟩
  · change -piBound ≤ ord x W
    unfold n at low
    linarith only [hb,low]
  · change -(piBound+1) ≤ 4*ord x T
    change ord x H-α ≤ 3*e+4*ord x T+1 at TH
    unfold n at low
    linarith only [TH,low]

/-- Both local upper bounds on the pole of Φz, from its linear
presentation and its fourth-power companion identity. -/
theorem alpha_second_companion_pole_local (x : F) {R T W d num source lam Φ : E}
    (Rn : R≠0) (Tn : T≠0) (Wn : W≠0) (dn : d≠0) (Gn : num≠0)
    (Yn : source≠0) (ln : lam≠0) (Φn : Φ≠0)
    (linear : Φ=d*R+num*T) (fourth : Φ^4+lam*source*T^4=d^4*W)
    (lam0 : ord x lam=0) (piBound : ℤ) (bound : -piBound ≤ ord x W) :
    let pole := max 0 (-ord x Φ)
    0 < pole →
      pole ≤ max (-(ord x d+ord x R)) (-(ord x num+ord x T)) ∧
      4*pole ≤ max (piBound-4*ord x d) (-ord x source-4*ord x T) := by
  let pole := max 0 (-ord x Φ)
  change 0 < pole →
    pole ≤ max (-(ord x d+ord x R)) (-(ord x num+ord x T)) ∧
      4*pole ≤ max (piBound-4*ord x d) (-ord x source-4*ord x T)
  intro hz
  have z : pole= -ord x Φ := by unfold pole; rw [max_eq_right (by unfold pole at hz; omega)]
  have lower := min_le_ord_add x (mul_ne_zero dn Rn) (mul_ne_zero Gn Tn)
    (linear ▸ Φn)
  rw [←linear,ord_mul x dn Rn,ord_mul x Gn Tn] at lower
  have four : Φ^4=d^4*W+lam*source*T^4 := by rw [←fourth,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have upper := min_le_ord_add x (mul_ne_zero (pow_ne_zero _ dn) Wn)
    (mul_ne_zero (mul_ne_zero ln Yn) (pow_ne_zero _ Tn)) (four ▸ pow_ne_zero _ Φn)
  rw [←four,ord_mul x (pow_ne_zero _ dn) Wn,ord_mul x (mul_ne_zero ln Yn) (pow_ne_zero _ Tn),
    ord_mul x ln Yn,ord_pow x dn,ord_pow x Tn,ord_pow x Φn,lam0,zero_add] at upper
  have termOrd : min (4*ord x d-piBound) (ord x source+4*ord x T) ≤ 4*ord x Φ :=
    (min_le_min (by omega) (by omega)).trans upper
  refine ⟨?_,?_⟩
  · rw [z]
    rcases le_total (ord x d+ord x R) (ord x num+ord x T) with h|h
    · rw [min_eq_left h] at lower
      exact (by omega : -ord x Φ ≤ -(ord x d+ord x R)).trans (le_max_left _ _)
    · rw [min_eq_right h] at lower
      exact (by omega : -ord x Φ ≤ -(ord x num+ord x T)).trans (le_max_right _ _)
  · rw [z]
    rcases le_total (4*ord x d-piBound) (ord x source+4*ord x T) with h|h
    · rw [min_eq_left h] at termOrd
      exact (by omega : 4*(-ord x Φ) ≤ piBound-4*ord x d).trans (le_max_left _ _)
    · rw [min_eq_right h] at termOrd
      exact (by omega : 4*(-ord x Φ) ≤ -ord x source-4*ord x T).trans (le_max_right _ _)


theorem alpha_polar_order_rows (x : F) {a p q v M gamma R : E}
    (an : a≠0) (qn : q≠0) (Mn : M≠0) (γn : gamma≠0) (Rn : R≠0)
    (γ0 : ord x gamma=0) (line : q*v+p=M*a*(gamma*R)^2)
    (e i m : ℤ) (me : ord x M=e) (m0 : 0 ≤ m) (q0 : 0 ≤ ord x q)
    (vO : v=0 ∨ e-i-m ≤ ord x v) (pO : p=0 ∨ (m+1)/2+(e-i) ≤ ord x p)
    (positive : 0 < m → v≠0 ∧ ord x v=e-i-m) :
    min ((m+1)/2) (ord x q-m)-i ≤ ord x a+2*ord x R ∧
    (ord x q-m<(m+1)/2 → ord x q-m-i-ord x a=2*ord x R) := by
  have qv : q*v=0 ∨ ord x q+e-i-m ≤ ord x (q*v) := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,mul_zero])
    have h := vO.resolve_left z
    rw [ord_mul x qn z]
    exact Or.inr (by omega)
  have total := general_ord_add_lower x (line.symm ▸
    mul_ne_zero (mul_ne_zero Mn an) (pow_ne_zero _ (mul_ne_zero γn Rn))) qv pO
  rw [line,ord_mul x (mul_ne_zero Mn an) (pow_ne_zero _ (mul_ne_zero γn Rn)),
    ord_mul x Mn an,ord_pow x (mul_ne_zero γn Rn),ord_mul x γn Rn,γ0,zero_add,me] at total
  constructor
  · rcases le_total (ord x q-m) ((m+1)/2) with h|h
    · rw [min_eq_right h]
      rw [min_eq_left (by omega)] at total
      omega
    · rw [min_eq_left h]
      rw [min_eq_right (by omega)] at total
      omega
  · intro h
    have mP : 0 < m := by omega
    obtain ⟨vn,vo⟩ := positive mP
    have t : p=0 ∨ ord x q+ord x v < ord x p := pO.imp_right (by rw [vo]; omega)
    have eq := (general_ord_polar x qn vn Mn an γn γ0 line t).2
    rw [vo,me] at eq
    omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeAlphaSecondQuarticOrder6407

-- Source unit NativeAlphaTerminalSLowerLocal6407.lean
section UnitOfNativeAlphaTerminalSLowerLocal6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4700

variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]

theorem terminal_wronskian_order_bound (x : F) {u p : E} (sq : rationalDerivative u=p^2)
    (n : ℤ) (lower : u=0 ∨ n≤ ord x u) : p=0 ∨ n/2≤ ord x p := by
  by_cases pn : p=0
  · exact Or.inl pn
  have dn : rationalDerivative u≠0 := sq.symm ▸ pow_ne_zero 2 pn
  have un : u≠0 := fun z => dn (by rw [z,general_derivative_zero])
  have bound := rational_derivative_lower_of_bound x un dn n (lower.resolve_left un)
  rw [sq,ord_pow x pn] at bound
  exact Or.inr (by omega)

theorem terminal_determinant_order_lower (x : F) {p q r M k : E}
    (qn : q≠0) (mn : M≠0) (kn : k≠0) (eq : M^2*k=p^2+q*r)
    (a : ℤ) (pc : p=0 ∨ a≤2*ord x p) (qc : r=0 ∨ a≤ ord x q+ord x r) :
    a-2*ord x M≤ ord x k := by
  have one : p^2=0 ∨ a≤ ord x (p^2) := by
    by_cases z : p=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0)])
    rw [ord_pow x z]
    exact Or.inr (pc.resolve_left z)
  have two : q*r=0 ∨ a≤ ord x (q*r) := by
    by_cases z : r=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x qn z]
    exact Or.inr (qc.resolve_left z)
  have s := general_ord_add_lower x (eq ▸ mul_ne_zero (pow_ne_zero _ mn) kn) one two
  rw [min_self,←eq,ord_mul x (pow_ne_zero _ mn) kn,ord_pow x mn] at s
  omega

/-- General bound for S, using the ordinary quartic and determinant.
For a low site the allowance i is one. -/
theorem terminal_S_ordinary_budget (a h m k u z e i : ℤ)
    (low : i=0 ∨ i=1) (e0 : 0≤ e) (m0 : 0 ≤ m) (hl : -i≤ h)
    (mk : m≤ k+2*i) (ak : a/2≤ k+2*i) (z1 : z≤1)
    (quartic : -(max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h)))≤ z+4*u) :
    -3*i≤ k+u := by
  have K0 : 0≤ k+2*i := by omega
  have bound : (max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h)))≤4*(k+2*i)+1+3*i := by
    apply max_le
    · omega
    apply max_le
    · rcases low with z|z <;> omega
    · omega
  rcases low with z|z <;> omega

/-- At order one a translated nonfit raises the determinant by an order.
A fit needs only the free-row contact and the exclusion of the sole
small exceptional determinant configuration. -/
theorem terminal_S_order_one_budget (a h m k u z : ℤ)
    (m0 : 0 ≤ m) (h0 : -1≤ h) (z1 : z≤1)
    (mk : m≤ k+2) (ak : a/2≤ k+2)
    (nonfit_fit :
      (m≤ k+1 ∧ -(max (a+2) (max (4*m+3) (2*m+a+2-h)))≤ z+4*u) ∨
      (-(a+2)≤ z+4*u ∧ (k= -2 → a+z≤1))) :
    -2≤ k+u := by
  rcases nonfit_fit with ⟨mB,ord⟩|⟨ord,except⟩
  · have mB' : 0≤ k+1 := by omega
    have up : max (a+2) (max (4*m+3) (2*m+a+2-h))≤4*(k+2)+2 := by
      apply max_le <;> try omega
    omega
  · by_cases low : k= -2
    · have h := except low
      omega
    · omega


private theorem terminal_slope_order_lower (x : F) {a b c v H : E}
    (an : a≠0) (bn : b≠0) (hn : H≠0) (form : H=a*v^4+b*v^2+c)
    (n minV : ℤ) (vO : v=0 ∨ minV≤ ord x v)
    (aB : n≤ ord x a+4*minV) (bB : n≤ ord x b+2*minV) (cB : c=0 ∨ n≤ ord x c) :
    n≤ ord x H := by
  have aV : a*v^4=0 ∨ n≤ ord x (a*v^4) := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (4:ℕ)≠0),mul_zero])
    rw [ord_mul x an (pow_ne_zero 4 z),ord_pow x z]
    have v := vO.resolve_left z
    exact Or.inr (by omega)
  have bV : b*v^2=0 ∨ n≤ ord x (b*v^2) := by
    by_cases z : v=0
    · exact Or.inl (by rw [z,zero_pow (by decide : (2:ℕ)≠0),mul_zero])
    rw [ord_mul x bn (pow_ne_zero 2 z),ord_pow x z]
    have v := vO.resolve_left z
    exact Or.inr (by omega)
  by_cases z : a*v^4+b*v^2=0
  · rw [form,z,zero_add] at hn ⊢
    exact cB.resolve_left hn
  have left := general_ord_add_lower x z aV bV
  rw [min_self] at left
  have low := general_ord_add_lower x (form ▸ hn) (Or.inr left) cB
  rwa [min_self,←form] at low

/-- The order-one S bound on the actual translated quartic data. -/
theorem terminal_S_at_order_one (x : F) {a b c v p q r M k U H : E}
    (an : a≠0) (bn : b≠0) (qn : q≠0) (mn : M≠0) (kn : k≠0)
    (hn : H≠0) (form : H=a*v^4+b*v^2+c)
    (det : M^2*k=p^2+q*r) (me : ord x M=1)
    (a0 : 0≤ ord x a) (b0 : 0≤ ord x b) (c1 : c=0 ∨ 1≤ ord x c)
    (pd : rationalDerivative (a*c)=p^2) (qd : rationalDerivative (a*b)=q^2)
    (rd : rationalDerivative (b*c)=r^2)
    (qV : 0≤ ord x (q^2*v))
    (mix : v≠0 → (p=0 ∨ 1≤2*ord x p+ord x v) ∧ (r=0 ∨ 1≤2*ord x r+ord x v))
    (o g y z f₂ : ℤ) (o0 : -1≤ o) (g0 : 0≤ g) (y0 : 0≤ y) (y1 : y≤1) (z1 : z≤1)
    (fB : o=2*f₂+z) (fA : ord x a+ord x b-1=2*o+y)
    (qB : ord x q=o+2*g) (hB : ord x H=ord x a+3+z+4*ord x U) :
    -2≤ ord x k+ord x U := by
  let α := ord x a
  let β := ord x b
  let θ := ord x q
  let h := β-1
  have a0' : 0≤α := a0
  have b0' : 0≤β := b0
  have pC : p=0 ∨ (α+1)/2≤ ord x p := by
    apply terminal_wronskian_order_bound x pd
    by_cases z : c=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x an z]
    have cO := c1.resolve_left z
    exact Or.inr (by unfold α; omega)
  have qC : (α+β)/2≤θ := (terminal_wronskian_order_bound x qd (α+β)
    (Or.inr (by rw [ord_mul x an bn]))).resolve_left qn
  have rC : r=0 ∨ (β+1)/2≤ ord x r := by
    apply terminal_wronskian_order_bound x rd
    by_cases z : c=0
    · exact Or.inl (by rw [z,mul_zero])
    rw [ord_mul x bn z]
    have cO := c1.resolve_left z
    exact Or.inr (by unfold β; omega)
  have kC := terminal_determinant_order_lower x qn mn kn det (α/2)
    (pC.imp_right (by omega)) (rC.imp_right (by intro rO; change _≤θ+_; omega))
  rw [me] at kC
  have fitBudget (fit : v=0 ∨ 1≤ ord x v) : -2≤ ord x k+ord x U := by
    have lo := terminal_slope_order_lower x an bn hn form 1 1 fit
      (by omega) (by omega) c1
    rw [hB] at lo
    have ex (k2 : ord x k= -2) : α+z≤1 := by
      by_contra! ex
      have a1 : α=1 := by omega
      have zEq : z=1 := by omega
      change α+β-1=2*o+y at fA
      have op : 1≤ o := by omega
      have bp : 2≤β := by omega
      have qp : 1≤θ := by change θ=o+2*g at qB; omega
      have kd := terminal_determinant_order_lower x qn mn kn det 2
        (pC.imp_right (by omega)) (rC.imp_right (by intro rO; change _≤θ+_; omega))
      rw [me,k2] at kd
      omega
    have h' : -(α+2)≤ z+4*ord x U := by change 1≤α+3+z+4*ord x U at lo; omega
    exact terminal_S_order_one_budget α h 0 (ord x k) (ord x U) z (by omega)
      (by unfold h; omega) z1 (by omega) (by omega) (Or.inr ⟨h',ex⟩)
  by_cases fit : v=0 ∨ 1≤ ord x v
  · exact fitBudget fit
  have vn : v≠0 := fun e => fit (Or.inl e)
  have v0 : ord x v≤0 := by by_contra! h; exact fit (Or.inr (by omega))
  let m := -ord x v
  have vo : ord x v= -m := by unfold m; ring
  have m0 : 0 ≤ m := by unfold m; omega
  obtain ⟨pV,rV⟩ := mix vn
  rw [ord_mul x (pow_ne_zero _ qn) vn,ord_pow x qn,vo] at qV
  rw [vo] at pV rV
  have nonfit := terminal_determinant_order_lower x qn mn kn det (m+1)
    (pV.imp_right (by omega)) (rV.imp_right (by omega))
  rw [me] at nonfit
  let P := max (α+2) (max (4*m+3) (2*m+α+2-h))
  have aP : α+2≤ P := le_max_left _ _
  have mP : 4*m+3≤ P := (le_max_left _ _).trans (le_max_right _ _)
  have bP : 2*m+α+2-h≤ P := (le_max_right _ _).trans (le_max_right _ _)
  have wO : α+3-P≤ ord x H := by
    apply terminal_slope_order_lower x an bn hn form _ (-m) (Or.inr (by rw [vo]))
    · change α+3-P≤α+4*(-m)
      omega
    · change α+3-P≤β+2*(-m)
      unfold h at bP
      omega
    · exact c1.imp_right (by omega)
  rw [hB] at wO
  have uC : -P≤ z+4*ord x U := by change α+3-P≤α+3+z+4*ord x U at wO; omega
  exact terminal_S_order_one_budget α h m (ord x k) (ord x U) z m0
    (by unfold h; omega) z1 (by omega) (by omega) (Or.inl ⟨by omega,uC⟩)

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativeAlphaTerminalSLowerLocal6407
