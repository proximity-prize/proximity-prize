import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalCoreOrders6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxHeartbeats 380000

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

private theorem nz (u : K[X]) (h : u≠0) : planeMap u≠0 :=
  (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h

theorem NativeAlphaData.TerminalData.slope_order {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} {A : NativeAlphaData s p q R T}
    {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r : K[X]}
    (data : A.TerminalData B r) (x : L) :
    let H := ext ((D.f1.map planeMap).eval (planeValue s))
    let a := ext (planeMap (D.gj 2))
    let M := ext (planeMap Ndom)
    let z := ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))
    H≠0 ∧ ord x H=ord x a+3*ord x M+z+
      4*(ord x (ext R)-ord x (ext (planeMap (A.secondG B)))) := by
  have en (u : E) (hn : u≠0) : ext u≠0 := (_root_.map_ne_zero ext).mpr hn
  have Mn : Ndom≠0 := fun z => by
    have h := locator_degree
    rw [z,natDegree_zero] at h
    omega
  let source := alphaY (C A.eta) B.num B.den
  let a := ext (planeMap (D.gj 2))
  let M := ext (planeMap Ndom)
  let g := ext (planeMap (C A.gamma))
  let Y₀ := ext (planeMap source)
  let U := ext data.direction
  have gn := en _ (nz _ (C_ne_zero.mpr A.gamma_ne))
  have an := en _ (nz _ D.g2_ne_zero)
  have mn := en _ (nz _ Mn)
  have sn : Y₀≠0 := en _ (nz source (alphaY_separable B.coprime).ne_zero)
  have un := en _ data.direction_ne
  have rg := en _ (nz _ data.secondG_ne)
  have eq : ext ((D.f1.map planeMap).eval (planeValue s))=g^4*a*M^3*Y₀*U^4 := by
    simpa only [source,Y₀,a,M,g,U,map_mul,map_pow] using congrArg ext data.slope_eq
  have h := congrArg (ord x) eq
  rw [ord_mul x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gn) an) (pow_ne_zero 3 mn)) sn)
      (pow_ne_zero 4 un),ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gn) an) (pow_ne_zero 3 mn)) sn,
    ord_mul x (mul_ne_zero (pow_ne_zero 4 gn) an) (pow_ne_zero 3 mn),
    ord_mul x (pow_ne_zero 4 gn) an,ord_pow x gn,ord_pow x mn,ord_pow x un] at h
  have g0 : ord x g=0 := extended_constant_order x _
  rw [g0] at h
  simp only [Nat.cast_ofNat,mul_zero,zero_add] at h
  have rh := congrArg (ord x ∘ ext) data.R_eq
  simp only [Function.comp_apply,map_mul,ord_mul x rg un] at rh
  refine ⟨eq.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gn) an)
    (pow_ne_zero 3 mn)) sn) (pow_ne_zero 4 un),?_⟩
  change ord x (ext ((D.f1.map planeMap).eval (planeValue s)))=ord x a+3*ord x M+ord x Y₀+
    4*(ord x (ext R)-ord x (ext (planeMap (A.secondG B))))
  linarith only [h,rh]

/-- The first quartic term cannot be uniquely minimal below the available
vertical contact. The constant term may vanish identically. -/
theorem terminal_quartic_first_bound
    {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2] (x : F)
    {a b c V H : FractionRing F[X]} (an : a≠0) (bn : b≠0) (vn : V≠0) (hn : H≠0)
    (eq : H=a*V^4+b*V^2+c) (d : ℤ) (lower : c=0 ∨ d≤ ord x c) :
    min d (min (ord x b+2*ord x V) (ord x H))≤ ord x a+4*ord x V := by
  have aN : a*V^4≠0 := mul_ne_zero an (pow_ne_zero 4 vn)
  have bN : b*V^2≠0 := mul_ne_zero bn (pow_ne_zero 2 vn)
  have rel : a*V^4=(b*V^2+H)+c := by
    rw [eq]
    linear_combination -((b*V^2)+c)*CharTwo.two_eq_zero (R:=FractionRing F[X])
  have low : min d (min (ord x (b*V^2)) (ord x H))≤ ord x (a*V^4) := by
    by_cases z : b*V^2+H=0
    · rw [rel,z,zero_add] at aN ⊢
      exact (min_le_left _ _).trans (lower.resolve_left aN)
    have first := min_le_ord_add x bN hn z
    have bound := general_ord_add_lower x (rel ▸ aN) (Or.inr first) lower
    rw [←rel,min_comm] at bound
    exact bound
  simpa only [ord_mul x an (pow_ne_zero 4 vn),ord_mul x bn (pow_ne_zero 2 vn),ord_pow x vn,
    Nat.cast_ofNat] using low

theorem terminal_node_quartic_R_bound
    {F : Type*} [Field F] (x : F) {R T M : FractionRing F[X]}
    (Rn : R≠0) (Tn : T≠0) (Mn : M≠0) (me : ord x M=1)
    (n : ℤ) (lower : n≤ ord x (R^4+M*T^4)) :
    n≤4*ord x R := by
  have lhs := ord_pow x Rn (n:=4)
  have rhs := ord_mul x Mn (pow_ne_zero 4 Tn)
  rw [ord_pow x Tn,me] at rhs
  have le : ord x (R^4)≠ord x (M*T^4) := by
    rw [lhs,rhs]
    push_cast
    omega
  rcases lt_or_gt_of_ne le with lo|hi
  · have e := (ord_add_of_lt x (pow_ne_zero 4 Rn) (mul_ne_zero Mn (pow_ne_zero 4 Tn)) lo).2
    rw [e,lhs] at lower
    exact lower
  · have e := (ord_add_of_lt x (mul_ne_zero Mn (pow_ne_zero 4 Tn)) (pow_ne_zero 4 Rn) hi).2
    rw [add_comm] at e
    rw [e] at lower
    rw [lhs] at hi
    exact lower.trans hi.le


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
