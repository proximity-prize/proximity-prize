import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerHasse2Local6430
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSmallNative6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondInfinity6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => algebraMap K L
local notation "ext" => (extend jK)

private theorem nz (p : K[X]) (pn : p≠0) : planeMap p≠0 :=
  fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))

private noncomputable def support (u : G) : Finset L :=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset

private theorem sum_extended (u : E) (un : u≠0) (sites : Finset L) (h : support (ext u)⊆sites) :
    (∑ x∈sites,ord x (ext u))=spatialDegree u := by
  rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un

private theorem sum_poles (u : G) (sites : Finset L) (h : (ratModel u).denom.roots.toFinset⊆sites) :
    (∑ x∈sites,max 0 (-ord x u))=((ratModel u).denom.natDegree:ℤ) := by
  rw [←show ∑ x∈sites,(((-ord x u).toNat:ℕ):ℤ)=∑ x∈sites,max 0 (-ord x u) by
    apply Finset.sum_congr rfl
    intro x _
    omega,←Nat.cast_sum]
  exact_mod_cast sum_neg_ord_eq_denom_degree u sites h

/-- Actual finite-pole bound in the three lower terminal power cases.
All signed contributions are summed on a common complete support. -/
theorem native_alpha_small_power_finite {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φzero : A.secondPhi B=0)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<457000)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (js : j≤2) (a e : K[X]) (an : a≠0) (en : e≠0) (df : (a*e).derivative≠0)
    (gd : A.secondG B=a^(2^j)) (ed : B.den=e^(2^j)) :
    8*((ratModel (ext (nativeShiftedQuotient s q r))).denom.natDegree:ℤ) +
      ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) ≤
      2*(4*spatialDegree (nativeDeterminantValue p q r)+2*spatialDegree A.P+
        spatialDegree A.layer.next+20*((D.n0+D.n1:ℕ):ℤ)-4*(D.n1:ℤ)-16*(D.n3:ℤ))+4*(B.den.natDegree:ℤ) := by
  let u := nativeShiftedQuotient s q r
  let k := nativeDeterminantValue p q r
  let f₂ := B.next
  let poleSites := (ratModel (ext u)).denom.roots.toFinset
  let sites := ((support (ext k)∪support (ext A.P))∪(support (ext f₂)∪poleSites))∪(alphaThreeSites D∪orderOneSites D)
  have zp : poleSites⊆sites := (Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left
  have sk : support (ext k)⊆sites := (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have sp : support (ext A.P)⊆sites := (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have sf : support (ext f₂)⊆sites := (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left
  have st : alphaThreeSites D⊆sites := Finset.subset_union_left.trans Finset.subset_union_right
  have so : orderOneSites D⊆sites := Finset.subset_union_right.trans Finset.subset_union_right
  have kn := native_determinant_nonzero s p q r p2 q2 r2
  have pn := A.cross_ne_of_secondPhi_zero B Φzero (A.phi_ne r p0 p2 q2 r2 normal)
  have hc : (2:ℕ)^j=1 ∨ (2:ℕ)^j=2 ∨ (2:ℕ)^j=4 := by interval_cases j <;> decide
  have sum := Finset.sum_le_sum (s:=sites) (fun x _ =>
    native_alpha_small_power_place A B p0 bn qn r p2 q2 r2 Rn Tn Φzero normal width cap primitive a an _ hc gd x)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at sum
  have h3sum : ∑ i ∈ sites, alphaThreeCredit D i = (D.n3 : ℤ) := by
    unfold alphaThreeCredit
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr st, alphaThreeSites_card D cap]
  rw [sum_poles _ _ zp,sum_extended k kn sites sk,sum_extended A.P pn sites sp,
    sum_extended f₂ B.next_ne sites sf,h3sum,sum_one_credit D sites so] at sum
  have ep := B6430Wall1Hasse2.second_ratio_even_root_cap_tight A B j a e an en df gd ed sites
  have em : 4*((2^j:ℕ):ℤ)*(∑ x∈sites,
      (ord x (ext (planeMap a))-ord x (ext (planeMap a))%2))≤4*(B.den.natDegree:ℤ)+
        (alphaY (C A.eta) B.num B.den).natDegree := by
    simpa only [extended_polynomial_order, terminalDerivativeCharge, ← Finset.mul_sum, mul_assoc] using ep
  rw [Finset.sum_sub_distrib] at em
  have low := sum_allowance_le D sites
  have deg := A.second_layer_degree_eq B
  change spatialDegree A.layer.next=2*spatialDegree f₂+_ at deg
  linarith only [sum,em,low,deg]

/-- The form of the terminal bound used by the rational projection. -/
theorem native_alpha_small_power_degree {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φzero : A.secondPhi B=0)
    (normal : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<457000)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (j : ℕ) (js : j≤2) (a e : K[X]) (an : a≠0) (en : e≠0) (df : (a*e).derivative≠0)
    (gd : A.secondG B=a^(2^j)) (ed : B.den=e^(2^j)) :
    8*(1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))-
       spatialDegree (planeMap q*nativeShiftedQuotient s q r)) +
      ((alphaY (C A.eta) B.num B.den).natDegree : ℤ) ≤
      2*(4*spatialDegree (nativeDeterminantValue p q r)+2*spatialDegree A.P+
        spatialDegree A.layer.next+20*((D.n0+D.n1:ℕ):ℤ)-4*(D.n1:ℤ)-16*(D.n3:ℤ))+4*(B.den.natDegree:ℤ) := by
  have places := native_alpha_small_power_finite A B p0 bn qn r p2 q2 r2 Rn Tn Φzero normal width
    cap primitive j js a e an en df gd ed
  let u := nativeShiftedQuotient s q r
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have on : rationalOdd (nativeBetaCoefficient D)≠0 := by
    rw [A.layer.odd_eq]
    exact mul_ne_zero A.layer.next_ne (pow_ne_zero _ (nz _ A.layer.den_ne))
  rw [spatialDegree_mul (nz _ qn) un,spatialDegree_algebraMap,
    native_nonsquare_q_degree bn q qn q2 width on]
  have low : -spatialDegree u≤((ratModel (ext u)).denom.natDegree:ℤ) := by
    rw [←spatialDegree_extend jK u un]
    change -(↑((ratModel (ext u)).num.natDegree)-↑((ratModel (ext u)).denom.natDegree):ℤ)≤_
    omega
  change 8*(1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))-
    (1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))+spatialDegree u))+((alphaY (C A.eta) B.num B.den).natDegree : ℤ)≤_
  linarith only [places,low]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
