import ProximityPrize.SubmissionBinaryLower.NativeAlphaSecondPlane6407
import ProximityPrize.SubmissionBinaryLower.FirstPlaces6430
set_option Elab.async false

/- Native degree comparisons retained from AlphaDiscBreaker6419. -/
namespace ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430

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

private noncomputable def support311 (u : G) : Finset L :=
  (ratModel u).num.roots.toFinset ∪ (ratModel u).denom.roots.toFinset

private theorem sum_extension311 (u : E) (un : u ≠ 0) (s : Finset L) (h : support311 (ext u) ⊆ s) :
    (∑ x ∈ s, ord x (ext u)) = spatialDegree u := by
  rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un
theorem first_finite6430 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (p0 : s.P0 ≠ 0) (bn : D.gj 1 ≠ 0) (qn : q ≠ 0) (r : K[X])
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (Cn : A.discriminant ≠ 0) (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 469000)
    (On : rationalOdd (nativeBetaCoefficient D) ≠ 0) :
    4 * (1048576 + spatialDegree (rationalOdd (nativeBetaCoefficient D))) +
      spatialDegree A.layer.next + ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ≤
      4 * spatialDegree (planeMap q * nativeShiftedQuotient s q r) +
      4 * spatialDegree (nativeDeterminantValue p q r) + 2 * spatialDegree A.P +
        4 * spatialDegree A.discriminant + 17 * ((D.n0 + D.n1 : ℕ) : ℤ) - 16 * (D.n3 : ℤ) +
          ((D.gj 2).natDegree:ℤ) ∧
    5 * (1048576 + spatialDegree (rationalOdd (nativeBetaCoefficient D))) +
      2 * spatialDegree A.layer.next + ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ≤
      5 * spatialDegree (planeMap q * nativeShiftedQuotient s q r) +
      5 * spatialDegree (nativeDeterminantValue p q r) + 2 * spatialDegree A.P +
        6 * spatialDegree A.discriminant + 22 * ((D.n0 + D.n1 : ℕ) : ℤ) - (D.n1:ℤ) - 20 * (D.n3 : ℤ) +
          ((D.gj 2).natDegree:ℤ) := by
  let a := planeMap (D.gj 2)
  let lead := ((D.gj 2).map jK).roots.toFinset
  let u := nativeShiftedQuotient s q r
  let k := nativeDeterminantValue p q r
  let set0 := ((support311 (ext u) ∪ support311 (ext k)) ∪
    (support311 (ext A.P) ∪ support311 (ext A.discriminant))) ∪ ((alphaThreeSites D ∪ lead) ∪ (support311 (ext a) ∪ support311 (ext A.layer.next)))
  let set := set0 ∪ orderOneSites D
  have one : orderOneSites D ⊆ set := Finset.subset_union_right
  have uw : support311 (ext u) ⊆ set :=
    Finset.subset_union_left.trans ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
  have kw : support311 (ext k) ⊆ set :=
    Finset.subset_union_right.trans ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
  have pw : support311 (ext A.P) ⊆ set :=
    Finset.subset_union_left.trans ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
  have cw : support311 (ext A.discriminant) ⊆ set :=
    Finset.subset_union_right.trans ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
  have tw : alphaThreeSites D ⊆ set := Finset.subset_union_left.trans
    ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left)
  have lc : lead ⊆ set := Finset.subset_union_right.trans
    ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left)
  have ca : support311 (ext a) ⊆ set := Finset.subset_union_left.trans
    ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left)
  have cf : support311 (ext A.layer.next) ⊆ set := Finset.subset_union_right.trans
    ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left)
  have xs := sum_extension311 A.layer.next A.layer.next_ne set cf
  have asum := sum_extension311 a (nz _ D.g2_ne_zero) set ca
  have asum' : (∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ) := by
    dsimp only [a] at asum
    rw [spatialDegree_algebraMap] at asum
    exact asum
  let z : ℤ := (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
  let odd (x : L) := ord x (ext a)%2
  have osum : (∑ x∈set,odd x)=z := by
    have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set
      lc
    unfold z
    rw [h,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [odd,a]
    rw [extended_polynomial_order]; omega
  have row (x : L) := first_places6430 A p0 bn qn r p2 q2 r2 Rn Tn norm Cn cap primitive x
  have h := Finset.sum_le_sum (s:=set) (fun x _ => (row x).1)
  have h₂ := Finset.sum_le_sum (s:=set) (fun x _ => (row x).2)
  change (∑ x ∈ set, (-5 * ord x (ext u)+2*ord x (ext A.layer.next)+odd x)) ≤
      ∑ x ∈ set, (5 * ord x (ext k) + 2 * ord x (ext A.P) + 6 * ord x (ext A.discriminant) +
        22 * squarePolarAllowance D x - orderOneCredit D x - 20 * alphaThreeCredit D x + ord x (ext a)) at h₂
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,osum,xs,asum'] at h₂
  change (∑ x ∈ set, (-4 * ord x (ext u)+ord x (ext A.layer.next)+odd x)) ≤
      ∑ x ∈ set, (4 * ord x (ext k) + 2 * ord x (ext A.P) + 4 * ord x (ext A.discriminant) +
        17 * squarePolarAllowance D x - 16 * alphaThreeCredit D x + ord x (ext a)) at h
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,osum,xs,asum'] at h
  rw [sum_extension311 u (native_shifted_quotient_nonzero s p0 q r q2 r2) set uw,
    sum_extension311 k (native_determinant_nonzero s p q r p2 q2 r2) set kw,
    sum_extension311 A.P (A.P_ne_of_discriminant_ne Cn) set pw,
    sum_extension311 A.discriminant Cn set cw,
    sum_three_credit D cap set tw] at h h₂
  rw [sum_one_credit D set one] at h₂
  have hlow := sum_allowance_le D set
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  rw [spatialDegree_mul (nz _ qn) un, spatialDegree_algebraMap,
    native_nonsquare_q_degree bn q qn q2 width On]
  constructor
  · unfold z at h
    linarith only [h, hlow]
  · unfold z at h₂
    linarith only [h₂, hlow]

private theorem first_project {t l n0 n1 n3 z a h k e eps phi rho d1 dy dp fo dc : ℤ}
    (hn0 : 0 ≤ n0) (hn1 : 0 ≤ n1) (hn3 : 0 ≤ n3) (hz : 0 ≤ z)
    (hzCap : z ≤ a) (hl : l = n0 + n1)
    (h2 : 5*(1048576+phi)+2*d1+z ≤ 5*e+5*k+2*dp+6*dc+22*l-n1-20*n3+a)
    (short46 : 1000*t+1310*(2*n0+n1)≤300469000+1195*n3)
    (ha : a ≤ t) (hh : h + 2 ≤ t) (heps : 0 ≤ eps)
    (hk : k + eps + 5 ≤ 2 * t) (hphi : 2 * phi + eps + 3 ≤ 2 * t)
    (hfdeg : phi = d1 + 2 * dy) (hdy : 0 ≤ dy)
    (hP : 2 * dp ≤ a + h - d1 - 1) (hF : 2 * fo + 1 ≤ d1) (hC : 4 * dc ≤ d1 + 2 * fo)
    (hR : 524288 + 4 * n3 ≤ rho + k + 3 * l)
    (h10 : 4*(1048576+phi)+d1+z ≤ 4*e+4*k+2*dp+4*dc+17*l-16*n3+a)
    (hcomp : e ≤ phi + t - 4 ∨ e ≤ 2 * phi + 2 * eps - 2)
    (hpol : e ≤ k ∨ e ≤ 2 * a + 4 * rho)
    (hsp : 2*(a+rho+fo-d1-dy) ≤ t-2 ∨ 4*(a+rho+fo-d1-dy) ≤ 2*(a+t-phi)-eps-7)
    (hfp : 2 * (dp + rho) ≤ 2 * dy + t - 4 ∨ 4 * (dp + rho) ≤ 4 * dy + 2 * (h + t - phi) - eps - 7) :
    282027*1000000 ≤ 1000000*t+2486881*n0+1243338*n1-1104114*n3-63521*z := by
  have sp : 4*(a+rho+fo-d1-dy-t)+2*phi+eps+7 ≤ 0 := by
    rcases hsp with u | u
    · linarith only [u,hphi]
    · linarith only [u,ha]
  rcases hcomp with hc | hc <;> rcases hpol with hp | hp <;> rcases hfp with hf | hf <;> linarith

theorem first_objective6430 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (p0 : s.P0 ≠ 0) (qn : q ≠ 0) (r : K[X])
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (gateI : 3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+(D.n3:ℤ))
    (short46 : 1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤300469000+1195*(D.n3:ℤ))
    (cn : A.discriminant ≠ 0) (cap : ∀ i, D.k i ≤ 3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 469000)
    (On : rationalOdd (nativeBetaCoefficient D) ≠ 0) :
    CrossObjective6430 D := by
  unfold CrossObjective6430
  let t : ℤ := (D.W_F : ℤ) - 5242874
  let l : ℤ := (D.n0 + D.n1 : ℕ)
  let a : ℤ := (D.gj 2).natDegree
  let h : ℤ := ((D.gj 1).natDegree : ℤ) - 2097152
  let Kd := nativeDeterminantValue p q r
  let k := spatialDegree Kd
  let E₀ := planeMap q * nativeShiftedQuotient s q r
  let e := spatialDegree E₀
  let ε := max 0 (spatialDegree (planeValue s) - wY)
  let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
  let ρ := spatialDegree R
  let d₁ := spatialDegree A.layer.next
  let dy : ℤ := A.layer.den.natDegree
  let dp := spatialDegree A.P
  let fo := spatialDegree (rationalOdd A.layer.next)
  let dc := spatialDegree A.discriminant
  have bn : D.gj 1 ≠ 0 := fun z => p0 (native_P0_zero_of_middle_zero s z)
  have qdeg := native_nonsquare_q_degree bn q qn q2 width On
  have uN := native_shifted_quotient_nonzero s p0 q r q2 r2
  have kN : Kd ≠ 0 := native_determinant_nonzero s p q r p2 q2 r2
  have EN : E₀ ≠ 0 := mul_ne_zero (nz _ qn) uN
  have phiCap : 2 * φ + ε + 3 ≤ 2 * t := by
    have u := native_wronskian_cap_with_excess s 2 1 q qn q2
    change 2 * (q.natDegree : ℤ) + ε ≤ 2 * (D.W_F : ℤ) + 1 - 2 * (2 : ℤ) * wY - 2 * (1 : ℤ) * wY - 2 * wY at u
    change (q.natDegree : ℤ) = 1048576 + φ at qdeg
    have w : (wY : ℤ) = 1048575 := by decide
    unfold t; omega
  have kcap : k + ε + 5 ≤ 2 * t := by
    have h := native_wronskian_quotient_cap s kN p2 q2 r2
    change k + ε + 5 ≤ 2 * ((D.W_F : ℤ) + 1 - 5242875) at h
    unfold t; omega
  have fdeg : φ = d₁ + 2 * dy := by
    have eq := congrArg spatialDegree A.layer.odd_eq
    have dn := nz _ A.layer.den_ne
    rw [spatialDegree_mul A.layer.next_ne (pow_ne_zero _ dn), spatialDegree_pow dn, spatialDegree_algebraMap] at eq
    exact eq
  have aCap : a ≤ t := by
    have e := D.natDegree_gj_le 2
    change (D.gj 2).natDegree ≤ D.W_F + 1 - 5242875 at e
    have w0 : 5242874 ≤ D.W_F := by have h := D.hWF_lo; change 5242875 ≤ D.W_F + 1 at h; omega
    unfold a t; omega
  have hCap : h + 2 ≤ t := by
    have e := D.natDegree_gj_le 1
    change (D.gj 1).natDegree ≤ D.W_F + 1 - 3145725 at e
    have w0 : 5242874 ≤ D.W_F := by have h := D.hWF_lo; change 5242875 ≤ D.W_F + 1 at h; omega
    unfold h t; omega
  have ⟨Rn, Rlo⟩ := native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
  obtain ⟨fin10,fin2⟩ := first_finite6430 A p0 bn qn r p2 q2 r2 Rn Tn norm cn cap primitive width On
  have Pcap : 2 * dp ≤ a + h - d₁ - 1 := by
    have hh := A.first_cross_degree bn (A.P_ne_of_discriminant_ne cn)
    change 2 * dp ≤ ((D.gj 2).natDegree : ℤ) + ((D.gj 1).natDegree : ℤ) - 2097152 - d₁ - 1 at hh
    unfold a h; linarith only [hh]
  have Fcap : 2 * fo + 1 ≤ d₁ := rationalOdd_spatial_cap _ A.nextOdd_ne
  have Ccap : 4 * dc ≤ d₁ + 2 * fo := A.discriminant_degree_cap cn
  have companion : e ≤ φ + t - 4 ∨ e ≤ 2 * φ + 2 * ε - 2 := by
    have rcap := native_r_wronskian_degree_cap s r r2
    exact native_shifted_degree_max s q r qn uN qdeg rcap
  let bPol := planeMap (C (Ndom.coeff 1)) * (planeMap (D.gj 2)) ^ 2 * R ^ 4
  have cnPol := nz _ (C_ne_zero.mpr locator_structure.2.1)
  have anPol := nz _ D.g2_ne_zero
  have relPol : E₀ = Kd + bPol := native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
  have bdegPol : spatialDegree bPol = 2 * a + 4 * ρ := by
    unfold bPol
    rw [spatialDegree_mul (mul_ne_zero cnPol (pow_ne_zero _ anPol)) (pow_ne_zero _ Rn),
      spatialDegree_mul cnPol (pow_ne_zero _ anPol), spatialDegree_pow anPol, spatialDegree_pow Rn,
      spatialDegree_algebraMap, spatialDegree_algebraMap, natDegree_C]
    push_cast; simp only [a, ρ, zero_add]
  have polar : e ≤ k ∨ e ≤ 2 * a + 4 * ρ := by
    have hd := spatialDegree_add_le (relPol ▸ EN)
    rw [← relPol, bdegPol] at hd
    exact le_max_iff.mp hd
  have plane : 2 * (dp + ρ) ≤ 2 * dy + t - 4 ∨ 4 * (dp + ρ) ≤ 4 * dy + 2 * (h + t - φ) - ε - 7 :=
    A.first_plane_degree_cap bn qn (A.P_ne_of_discriminant_ne cn) Rn p2 q2 width On
  have zCap : ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ≤ a := by
    obtain ⟨g,gn,_,fact⟩ := B6407ExteriorHasse.denominator_factor (D.gj 2) D.g2_ne_zero
    have hdn : B6407ScaledShearPullback.denominator (D.gj 2) ≠ 0 :=
      fun h => D.g2_ne_zero (by simpa [h] using fact.symm)
    have hd := congrArg Polynomial.natDegree fact
    rw [Polynomial.natDegree_mul gn hdn] at hd
    unfold a
    omega
  have row := first_project (t:=t) (z:=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)) (l:=l) (dy:=dy) (n0:=D.n0) (n1:=D.n1) (n3:=D.n3) (by positivity) (by positivity) (by positivity) (by positivity)
    zCap (by simp [l]) fin2 short46 aCap hCap (le_max_left 0 _) kcap phiCap fdeg (by unfold dy; positivity)
    Pcap Fcap Ccap Rlo fin10 companion polar (A.second_plane_degree_cap bn qn Rn p2 q2 width) plane
  right; left
  exact row

end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430

