import ProximityPrize.SubmissionBinaryLower.NativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionBaseScalar6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionEvenScalar6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionProductScalar6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionQuotientScalar6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionLogScalar6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionNonzeroScalar6432
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500

def score (t : Route) (k l pole₀ a d o z i b zd v : ℤ) : ℤ :=
  match t with
  | .even => 18*k-24*pole₀+4*a+6*d+o-z+57*i
  | .product => 117*k-120*pole₀+38*a+51*d-18*z+390*i-20*b+18*v
  | .quotient => 8*k-12*pole₀+3*a+6*d+o-2*z+31*i-4*b+8*zd+4*v
  | .logarithm => k-l+d+5*i-b+zd+v

section
variable {o g a h y m k Q l R T θ g₂ j d pole₀ π₀ zd i e b : ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ g₂ j d pole₀ π₀ zd i e

private theorem combine (p : Rows) (bs : 0 ≤ b ∧ b ≤ i)
    (g0 : 0 ≤ g) (gg : g=g₂) (yy : y=j)
    (at_node : e=1 → y=(if 0 < g then 1 else 0) ∧ j=(if 0 < g₂ then 1 else 0))
    (rel : l ≤ 2*pole₀-o) (par : l%2=y) (z0 : 0 ≤ pole₀)
    (boost : b=1 → a=0 → m+1 ≤ k+2*i)
    (tiny : i=0 → m=0 → a=3 → h=1 → pole₀=1 → 2 ≤ k) (H : ℤ) (hn : 0 ≤ H) :
    0  ≤  15*k-20*pole₀+3*a+6*d+2*o-a%2+50*i-2*b ∧
    ∀ (t : Route) (v J W : ℤ), 2*J=o-l+2*zd-2*a → 2*W=k+4*H-2*a →
      t.point (g-zd) J W R T v → 0  ≤  score t k l pole₀ a d o (a%2) i b zd v := by
  refine ⟨rowBase p bs g0 gg yy at_node rel par z0 boost tiny, ?_⟩
  intro t v J W je we pt
  cases t with
  | even =>
    change W%2=0 at pt
    exact rowEven p bs g0 gg yy at_node rel par z0 boost tiny (by clear * - we pt; omega)
  | product =>
    have hprod := rowProduct p bs g0 gg yy at_node rel par z0 boost tiny v pt
    have aux := rowAux6436 p bs g0 gg yy at_node rel par z0 boost tiny
    simp only [score]
    linarith only [hprod,aux]
  | quotient =>
    exact rowQuotient p bs g0 gg yy at_node rel par z0 boost tiny
      (by clear * - we; omega) v pt.1 pt.2
  | logarithm =>
    have dw : W-W%2-J-g+zd ≤ v := by
      have h : W-W%2-J-(g-zd) ≤ v := pt.2.1
      clear * - h
      omega
    exact rowLog p bs g0 gg yy at_node rel par z0 boost tiny v J W H hn je
      (by clear * - we; omega) pt.1 dw pt.2.2

end

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4900

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

attribute [local irreducible] Ndom

theorem site {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φn : A.secondPhi B≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<445000)
    (cap : ∀ i,D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x : L) :
    let k := ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x
    let l := -ord x (ext (nativeShiftedQuotient s q r))
    let pole₀ := max 0 (-ord x (ext (A.secondPhi B)))
    let i := squarePolarAllowance D x
    let a := ord x (ext (planeMap (D.gj 2)))
    let d := ord x (ext B.next)
    let o := ord x (ext A.layer.next)
    let b := orderOneCredit D x
    let zd := ord x (ext (planeMap B.den))
    let g := ord x (ext (planeMap A.G))
    (A.P≠0 → 0 ≤ 6*k-4*l-2*pole₀+a+11*d-4*o-a%2+28*i-6*b+3*ord x (ext A.P)) ∧
    (A.P=0 →
      0 ≤ 15*k-20*pole₀+3*a+6*d+2*o-a%2+50*i-2*b ∧
      ∀ (t : Route) (v J W : ℤ), 2*J=o-l+2*zd-2*a →
        2*W=ord x (ext (nativeDeterminantValue p q r))-2*a →
        t.point (g-zd) J W (ord x (ext R)) (ord x (ext T)) v →
        0 ≤ score t k l pole₀ a d o (a%2) i b zd v) := by
  obtain ⟨e,m,piBound,data,pay,node,boost⟩ := native_alpha_companion_order_rows A B p0 bn qn r p2 q2 r2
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
  refine ⟨?_,?_⟩
  · intro Pn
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
    exact rowNonzero data bs g0 g1 node par (le_max_left _ _) boost _ _ pos order (pay Pn)
  · intro Pzero
    obtain ⟨u,un,_,_,Gprop,Yprop,phiProp⟩ := A.cross_zero_proportional B Pzero
    have uN := (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr un))
    have u0 : ord x (ext (planeMap (C u)))=0 := extended_constant_order x u
    have Gn : ext (planeMap A.G)≠0 := (_root_.map_ne_zero ext).mpr (nz _
      (fun z => qn ((IsFractionRing.injective K[X] E) (by
        have h : planeMap q=A.layer.next*(planeMap A.G)^2 := A.layer.wronskian
        rw [h,z,map_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero]))))
    have Yn : ext (planeMap A.Y)≠0 := (_root_.map_ne_zero ext).mpr (nz _ (alphaY_separable A.layer.coprime).ne_zero)
    have gEq : ord x (ext (planeMap A.G))=ord x (ext (planeMap (A.secondG B))) := by
      rw [Gprop,map_mul,map_mul,ord_mul x uN Gn,u0,zero_add]
    have yEq : ord x (ext (planeMap A.Y))=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))) := by
      rw [Yprop,map_mul,map_mul,map_pow,map_pow,ord_mul x (pow_ne_zero _ uN) Yn,ord_pow x uN,u0,mul_zero,zero_add]
    have phiEq : ord x (ext (A.secondPhi B))=ord x (ext A.phi) := by
      rw [phiProp,map_mul,ord_mul x uN phin,u0,zero_add]
    have rel : -ord x (ext (nativeShiftedQuotient s q r)) ≤
        2*max 0 (-ord x (ext (A.secondPhi B)))-ord x (ext A.layer.next) := by omega
    have h0 : 0 ≤ alphaThreeCredit D x := by unfold alphaThreeCredit; split <;> decide
    have comb := combine data bs g0 gEq yEq node rel (par.trans yEq.symm) (le_max_left _ _) boost
      (by
        intro i0 m0 a3 h1 z1
        have f := data.factor
        have so := data.source
        have wr := data.wronskian
        have pol := data.polar_lower
        apply tiny_determinant6430 s p0 p q r qn p2 q2 r2 R T Rn norm primitive x a3 <;> omega)
      _ h0
    refine ⟨comb.1, ?_⟩
    intro t v J W je we pt
    exact comb.2 t v J W je (by rw [sub_add_cancel]; exact we) pt

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
