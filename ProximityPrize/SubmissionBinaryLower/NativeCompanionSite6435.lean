import ProximityPrize.SubmissionBinaryLower.Local48N
import ProximityPrize.SubmissionBinaryLower.CrossLog41
import ProximityPrize.SubmissionBinaryLower.CrossLog47
import ProximityPrize.SubmissionBinaryLower.NativeCompanionQuotient6435
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionLog6435
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionLog6435
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))


def score (route : Case) (k l pole₀ a d o z i _b P V : ℤ) : ℤ :=
  match route with
  | .product => 2*k-8*d+5*o+8*i+2*P+2*V
  | .flat => k-l-d+o-z+5*i+P
  | .logarithm => 17*k-6*l-14*pole₀+3*a+7*d-2*o-z+62*i+2*V+3*P

def scoreB (route : Case) (k l pole₀ a d o z i b P V : ℤ) : ℤ :=
  4*k-l-4*pole₀+a+d-z+14*i+P

theorem site {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φn : A.secondPhi B≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
    (cap : ∀ i,D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (Pn : A.P≠0) (x : L) :
    let k := ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x
    let l := -ord x (ext (nativeShiftedQuotient s q r))
    let pole₀ := max 0 (-ord x (ext (A.secondPhi B)))
    let i := squarePolarAllowance D x
    let a := ord x (ext (planeMap (D.gj 2)))
    let d := ord x (ext B.next)
    let o := ord x (ext A.layer.next)
    let b := orderOneCredit D x
    let g := ord x (ext (planeMap A.G))
    let θ := ord x (ext (planeMap q))
    ∀ (t : Case) (v : ℤ), k%2=0 →
      t.point k θ a g (ord x (ext R)) (ord x (ext T)) v →
      0 ≤ score t k l pole₀ a d o (a%2) i b (ord x (ext A.P)) v ∧
      0 ≤ scoreB t k l pole₀ a d o (a%2) i b (ord x (ext A.P)) v := by
  obtain ⟨e,m,piBound,data,pa47,_,sharp41,_,pay,node,boost⟩ := native_alpha_companion_order_rows40 A B p0 bn qn r p2 q2 r2
    Rn Tn Φn norm width cap primitive x
  have phin := (_root_.map_ne_zero ext).mpr (A.phi_ne r p0 p2 q2 r2 norm)
  have ueq := congrArg ext (A.shifted_eq r p2 q2 r2 norm)
  rw [map_mul,map_pow] at ueq
  have uord := congrArg (ord x) ueq
  rw [ord_mul x ((_root_.map_ne_zero ext).mpr A.layer.next_ne) (pow_ne_zero 2 phin),ord_pow x phin] at uord
  have bs := one_allowance6430 D x
  have fact := data.second_factor
  have src := data.second_source
  have g0 : 0 ≤ ord x (ext (planeMap A.G)) := by rw [extended_polynomial_order]; positivity
  have par : (-ord x (ext (nativeShiftedQuotient s q r)))%2 =
      ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))) := by
    clear * - fact src uord
    omega
  have cross := A.cross_eq B
  have Wn : ext (planeMap (A.cross B))≠0 := by
    intro z
    have aux := congrArg ext cross
    simp only [map_mul,map_pow,z,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at aux
    exact (_root_.map_ne_zero ext).mpr Pn aux
  have order : ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (planeMap (A.cross B))) := by
    have h := congrArg ext cross
    simp only [map_mul,map_pow] at h
    rw [h,ord_mul x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),ord_pow x Wn]
    rfl
  have pos : 0 ≤ ord x (ext (planeMap (A.cross B))) := by rw [extended_polynomial_order]; positivity
  have g1 : 0 ≤ ord x (ext (planeMap (A.secondG B))) := by
    rw [extended_polynomial_order]; positivity
  have nn := A.cross_order_nonnegative bn x Pn
  have f0 := (A.factor_orders bn x).1
  have te : ord x (ext T)+(ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x)+
      3*squarePolarAllowance D x ≥ 0 := by
    have low := native_general_T_place_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
    change max 0 (-ord x (ext T))+4*alphaThreeCredit D x ≤
      ord x (ext (nativeDeterminantValue p q r))+3*squarePolarAllowance D x at low
    clear * - low
    omega
  have lower : -ord x (ext (nativeShiftedQuotient s q r))+ord x (ext A.layer.next)+
      2*min (ord x (ext R)) (ord x (ext T)) ≤ 0 := by
    have fn : planeMap A.G≠0 := by
      intro z
      have h : planeMap q=A.layer.next*(planeMap A.G)^2 := A.layer.wronskian
      exact nz _ qn (by rw [h,z,zero_pow (by decide),mul_zero])
    have dn := (_root_.map_ne_zero ext).mpr (nz _ A.layer.den_ne)
    have gn := (_root_.map_ne_zero ext).mpr fn
    have rn := (_root_.map_ne_zero ext).mpr Rn
    have tn := (_root_.map_ne_zero ext).mpr Tn
    have eq : ext A.phi=ext (planeMap A.layer.den)*ext R+ext (planeMap A.G)*ext T := by
      rw [NativeAlphaData.phi,map_add,map_mul,map_mul]
    have z0 : 0 ≤ ord x (ext (planeMap A.layer.den)) := by rw [extended_polynomial_order]; positivity
    have h := min_le_ord_add x (mul_ne_zero dn rn) (mul_ne_zero gn tn)
      (show ext (planeMap A.layer.den)*ext R+ext (planeMap A.G)*ext T≠0 by rwa [←eq])
    rw [←eq,ord_mul x dn rn,ord_mul x gn tn] at h
    clear * - uord h z0 g0
    omega
  dsimp only
  intro t v ke pt
  have pe : (ord x (ext A.P)+ord x (ext B.next))%2=0 := by clear * - order; omega
  have ps : 0 ≤ ord x (ext A.P)+ord x (ext B.next) := by
    have low : 0 ≤ squarePolarAllowance D x ∧ squarePolarAllowance D x ≤ 1 := by
      unfold squarePolarAllowance; split <;> omega
    clear * - fact f0 nn src pe low
    omega
  have pd : ord x (ext B.next) ≤ ord x (ext A.P) := by clear * - order pos; omega
  have price := logarithm41 data g0 g1 te pd ps pe (pay Pn) par sharp41
  have gain := location48 data g0 g1 te pd ps pe (pay Pn) par node sharp41
  cases t with
  | product =>
    have hp := product data te ke pe (pay Pn) pt
    exact ⟨hp,gain⟩
  | flat =>
    have hp := flat data te ps pe (pay Pn) lower pt.1 pt.2
    exact ⟨hp,gain⟩
  | logarithm =>
    obtain ⟨A47,C47⟩ := logarithm data g0 g1 ke te bs (fun b z => boost b (.inl z)) par lower pt.1 pt.2.1 pt.2.2
    exact ⟨logarithm47 data ke g0 g1 te ps pd pe pt.2.1 pt.2.2 pa47
      (fun hv => (node hv).2) sharp41 (by linarith only [A47,bs.1]) price C47, gain⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35

