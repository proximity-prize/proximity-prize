import ProximityPrize.SubmissionBinaryLower.R3JointPowerCap6416
import ProximityPrize.SubmissionBinaryLower.NativeAlphaDerivativeCap6407
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
set_option maxHeartbeats 600000
set_option maxRecDepth 2500
set_option autoImplicit false
private theorem source_degree_at_twelve6416 {F : Type*} [Field F] [CharP F 2]
    (locator b yPoly a : F[X]) (γ : F) (gn : γ≠0) (ynz : yPoly≠0)
    (den : b.natDegree=0) (sparse : ∀ n, locator.coeff n≠0 → ∃ k : ℕ, n=2^k)
    (loc : locator*b^4=(C γ)^4*yPoly+a^(2^14))
    (floor : 8192≤yPoly.natDegree) (yn : yPoly.natDegree<15765) : yPoly.natDegree=8192 := by
    by_contra bad
    have above : 8192<yPoly.natDegree := by omega
    have top := congrArg (fun f : F[X] => f.coeff yPoly.natDegree) loc
    have cc : locator.coeff yPoly.natDegree=0 := by
      by_contra nz
      obtain ⟨k,hk⟩ := sparse _ nz
      by_cases b : k≤13
      · have m := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) b
        change 2^k≤8192 at m
        omega
      · have m := Nat.pow_le_pow_right (n:=2) (by decide) (show 14≤k by omega)
        change 16384≤2^k at m
        omega
    have nd : ¬(2^14 ∣ yPoly.natDegree) := fun v => (by omega : ¬(16384≤yPoly.natDegree)) (Nat.le_of_dvd (by omega) v)
    have zero : (a^(2^14)).coeff yPoly.natDegree=0 := by
      rw [←Polynomial.map_iterateFrobenius_expand 2 a 14,Polynomial.coeff_map,
        Polynomial.coeff_expand (by positivity),if_neg nd,map_zero]
    change (locator*b^4).coeff yPoly.natDegree=((C γ)^4*yPoly+a^(2^14)).coeff yPoly.natDegree at top
    rw [coeff_add,zero,add_zero,
        eq_C_of_natDegree_eq_zero den,←C_pow,coeff_mul_C,cc,zero_mul,←C_pow,coeff_C_mul,
        coeff_natDegree] at top
    exact (mul_ne_zero (pow_ne_zero 4 gn) (leadingCoeff_ne_zero.mpr ynz)) top.symm
variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

attribute [local irreducible] Ndom
theorem joint_degrees_at_twelve6416 (data : A.TerminalData B r)
    (bn : D.gj 1≠0) (qn : q≠0) (p0 : s.P0≠0)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<433774)
    (a e : K[X]) (gd : A.secondG B=a^(2^12)) (ed : B.den=e^(2^12))
    (capY : terminalCoordinates A B r 15-2*terminalCoordinates A B r 19<15765) :
    B.den.natDegree=0 ∧ (alphaY (C A.eta) B.num B.den).natDegree=8192 ∧
    B.num.natDegree=2048 ∧ (a*e).derivative.natDegree=0 := by
  let yPoly := alphaY (C A.eta) B.num B.den
  have Y_ne : yPoly≠0 := (alphaY_separable (c:=C A.eta) B.coprime).ne_zero
  have floor := A.second_ratio_locator_floor6416 B 12 a e gd ed (R3Locator6416.locatorCoeff_ne (12+1) (by decide))
  change 8192+4*B.den.natDegree≤yPoly.natDegree at floor
  have phys := (native_terminal_high_degrees data bn qn p0 q2 r2 width).degree_Y
  rw [spatialDegree_algebraMap] at phys
  have yr : ((yPoly.natDegree:ℕ):ℚ)<15765 := phys.trans_lt capY
  have yn : yPoly.natDegree<15765 := by exact_mod_cast yr
  have pd : B.den.natDegree=4096*e.natDegree := by rw [ed,natDegree_pow] <;> rfl
  have den : B.den.natDegree=0 := by omega
  have loc := B.locator
  change Ndom*B.den^4=(C A.gamma)^4*yPoly+(A.secondG B)^4 at loc
  have pw : (a^(2^12))^4=a^(2^14) := (pow_mul a _ _).symm
  rw [gd,pw] at loc
  have sparse := (subDomPoly_linearized_and_coeff1 21 le_rfl).1
  rw [subDomPoly_21] at sparse
  have value := source_degree_at_twelve6416 Ndom B.den yPoly a A.gamma A.gamma_ne Y_ne den sparse loc (by omega) yn
  have lo := alphaY_degree_lower (C A.eta) B.num B.den (natDegree_C _) B.den_ne
  change 4*max B.num.natDegree B.den.natDegree≤yPoly.natDegree at lo
  have maxDeg := natDegree_add_le (B.num^4) (B.den^4*(Polynomial.X+(C A.eta)^2*Polynomial.X^2))
  have small := natDegree_mul_le (p:=B.den^4) (q:=Polynomial.X+(C A.eta)^2*Polynomial.X^2)
  have part := natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2)
  have prod := natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2)
  change yPoly.natDegree≤_ at maxDeg
  simp only [natDegree_pow,natDegree_C,natDegree_X,den] at maxDeg small part prod
  have num : B.num.natDegree=2048 := by omega
  have deriv := A.second_ratio_derivative_cap B 12 a e gd ed
  change 2*(4096*(a*e).derivative.natDegree)≤yPoly.natDegree at deriv
  have even : (a*e).derivative.natDegree≠1 := by
    intro eq
    have nz : (a*e).derivative≠0 := fun h => by rw [h,natDegree_zero] at eq; omega
    have lead := leadingCoeff_ne_zero.mpr nz
    rw [←coeff_natDegree,eq,coeff_derivative] at lead
    simp at lead
    exact lead.2 (by simpa only [one_add_one_eq_two] using CharTwo.two_eq_zero (R:=K))
  exact ⟨den,value,num,by omega⟩
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
