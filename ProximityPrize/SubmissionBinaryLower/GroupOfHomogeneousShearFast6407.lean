import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralTzero6407
import ProximityPrize.SubmissionBinaryLower.SquarePlaces6430
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonzeroSquareDegree6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Square6430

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

private noncomputable def support (u : G) : Finset L :=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset

private theorem sum_extension (u : E) (un : u≠0) (s : Finset L) (h : support (ext u)⊆s) :
    (∑ x∈s,ord x (ext u))=spatialDegree u := by
  rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un


def BetaObjective (D : KerD45Data) : Prop :=
    261608000000 < 1000000*((D.W_F:ℤ)-5242874)+1915500*(D.n0:ℤ)+956700*(D.n1:ℤ)-
      964400*(D.n3:ℤ)-175100*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)

private theorem project (t k e l n m v z : ℤ) (hn : 0≤ n) (hm : 0≤ m) (hv : 0≤ v)
    (hw : t+2*(n+m)<469000) (hz : z≤ t) (hl : l=n+m) (first : 6*v≤ k+e+4*l)
    (second : 5*v+z≤ k+e+5*l) (upper : k+e≤4*t-1048576)
    (third : 6*v≤ e+2*t+2*l) (odd : 5*v+z≤ e+2*t+3*l) (noCross : 1000000*t+2501795*n+1250811*m-1061750*v-56231*z < 285354*1000000)
    (noLead : 1000000*t+2486881*n+1243338*m-1104114*v-63521*z < 282027*1000000)
    (cap : k+e≤6*t+2*l-2097152 ∨ e≤2*t-1048576) :
    261608000000 < 1000000*t+1915500*n+956700*m-964400*v-175100*z := by
  rcases cap with c|c <;> linarith

private theorem upper {D : KerD45Data} (S : KerD45Syzygy D)
    (q r : K[X]) (qn : q≠0) (un : nativeShiftedQuotient S q r≠0)
    (capr : (r.natDegree:ℤ)≤(D.W_F:ℤ)-5242874+3*wY-1)
    (capq : (q.natDegree:ℤ)≤(D.W_F:ℤ)-5242874)
    (epcap : max 0 (spatialDegree (planeValue S)-wY)≤1048576)
    (k l : ℤ) (kl : -2*l≤ k)
    (kcap : k+max 0 (spatialDegree (planeValue S)-wY)+5≤2*((D.W_F:ℤ)-5242874)) :
    k+spatialDegree (planeMap q*nativeShiftedQuotient S q r)≤4*((D.W_F:ℤ)-5242874)-1048576 ∧
    (k+spatialDegree (planeMap q*nativeShiftedQuotient S q r)≤6*((D.W_F:ℤ)-5242874)+2*l-2097152 ∨
     spatialDegree (planeMap q*nativeShiftedQuotient S q r)≤2*((D.W_F:ℤ)-5242874)-1048576) := by
  let v := planeValue S
  let p := planeMap r+planeMap q*v^2
  have pn : p≠0 := fun z => un (by change p/(planeMap Ndom)^2=0; rw [z,zero_div])
  have de : spatialDegree (planeMap q*nativeShiftedQuotient S q r)=
      (q.natDegree:ℤ)+spatialDegree p-4194304 := by
    rw [spatialDegree_mul (nz _ qn) un,spatialDegree_algebraMap]
    change (q.natDegree:ℤ)+spatialDegree (p/(planeMap Ndom)^2)=_
    rw [spatialDegree_div pn (pow_ne_zero _ Mn),spatialDegree_pow Mn,spatialDegree_algebraMap,locator_degree]
    norm_num
    ring
  rw [de]
  have nn : (wY:ℤ)=1048575 := by decide
  have hp : spatialDegree p≤ r.natDegree ∨
      spatialDegree p≤ q.natDegree+2*spatialDegree v := by
    by_cases vn : v=0
    · left
      unfold p
      rw [vn,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,spatialDegree_algebraMap]
    · have h := spatialDegree_add_le pn
      change spatialDegree p≤ max (spatialDegree (planeMap r)) (spatialDegree (planeMap q*v^2)) at h
      rw [spatialDegree_algebraMap,spatialDegree_mul (nz _ qn) (pow_ne_zero _ vn),
        spatialDegree_algebraMap,spatialDegree_pow vn] at h
      exact le_max_iff.mp h
  rcases hp with first|second
  · have ep := le_max_left (0:ℤ) (spatialDegree (planeValue S)-wY)
    refine ⟨?_, Or.inr ?_⟩ <;> linarith only [kcap,first,capr,capq,nn,ep]
  · have ep := le_max_right (0:ℤ) (spatialDegree v-wY)
    change k+max 0 (spatialDegree v-wY)+5≤2*((D.W_F:ℤ)-5242874) at kcap
    change max 0 (spatialDegree v-wY)≤1048576 at epcap
    refine ⟨?_, Or.inl ?_⟩ <;> linarith only [second,capq,kcap,ep,epcap,nn,kl]

theorem nonzero_square_objective {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]}
    (d : NativeNonzeroSquareData s p q r) (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0)
    (p2 : p ^ 2 = (D.gj 2 * D.gj 0).derivative)
    (q2 : q ^ 2 = (D.gj 2 * D.gj 1).derivative) (r2 : r ^ 2 = (D.gj 1 * D.gj 0).derivative)
    (cap : ∀ i, D.k i ≤ 3)
    (zcap : (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree ≤ D.W_F+1-5242875)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) ≠ 0) (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000) :
    CrossObjective6430 D ∨ BetaObjective D := by
  let a := planeMap (D.gj 2)
  let k := nativeDeterminantValue p q r
  let u := nativeShiftedQuotient s q r
  let Q := planeMap q
  let lead := ((D.gj 2).map jK).roots.toFinset
  let set := (support (ext Q) ∪ (support (ext k) ∪ support (ext u))) ∪
      (support (ext a) ∪ (lead ∪ alphaThreeSites D))
  have kn := native_determinant_nonzero s p q r p2 q2 r2
  have un := native_shifted_quotient_nonzero s p0 q r q2 r2
  have cs : support (ext k) ∪ support (ext u) ⊆ set :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have ks := sum_extension k kn set (Finset.subset_union_left.trans cs)
  have us := sum_extension u un set (Finset.subset_union_right.trans cs)
  have qs := sum_extension Q (nz _ qn) set (Finset.subset_union_left.trans Finset.subset_union_left)
  have co : lead ∪ alphaThreeSites D ⊆ set :=
    Finset.subset_union_right.trans Finset.subset_union_right
  have three := sum_three_credit D cap set (Finset.subset_union_right.trans co)
  have slots := sum_allowance_le D set
  let z : ℤ := (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
  let odd (x : L) := ord x (ext a)%2
  have osum : (∑ x∈set,odd x)=z := by
    have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set
      (Finset.subset_union_left.trans co)
    unfold z
    rw [h,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [odd,a]
    rw [extended_polynomial_order]; omega
  have row (x : L) := square_places d p0 bn qn p2 q2 r2 cap primitive x
  have h := Finset.sum_le_sum (s:=set) (fun x _ => (row x).1)
  have h₂ := Finset.sum_le_sum (s:=set) (fun x _ => (row x).2.1)
  have h₃ := Finset.sum_le_sum (s:=set) (fun x _ => (row x).2.2.1)
  have h₄ := Finset.sum_le_sum (s:=set) (fun x _ => (row x).2.2.2)
  change (∑ x∈set, 6*alphaThreeCredit D x) ≤
    ∑ x∈set, (ord x (ext k)+ord x (ext u)+ord x (ext Q)+4*squarePolarAllowance D x) at h
  change (∑ x∈set, (5*alphaThreeCredit D x+odd x)) ≤
    ∑ x∈set, (ord x (ext k)+ord x (ext u)+ord x (ext Q)+5*squarePolarAllowance D x) at h₂
  change (∑ x∈set, 6*alphaThreeCredit D x) ≤
    ∑ x∈set, (ord x (ext u)+3*ord x (ext Q)+2*squarePolarAllowance D x) at h₃
  change (∑ x∈set, (5*alphaThreeCredit D x+odd x)) ≤
    ∑ x∈set, (ord x (ext u)+3*ord x (ext Q)+3*squarePolarAllowance D x) at h₄
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,ks,us,qs,three,osum] at h h₂ h₃ h₄
  let t := (D.W_F:ℤ)-5242874
  let l : ℤ := (D.n0+D.n1:ℕ)
  let ε := max 0 (spatialDegree (planeValue s)-wY)
  have w : (wY:ℤ)=1048575 := by decide
  have kc : spatialDegree k+ε+5≤2*t := by
    have hk := native_wronskian_quotient_cap s kn p2 q2 r2
    change spatialDegree k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at hk
    unfold t; linarith only [hk]
  have ep : ε≤1048576 := by
    have hk : -2*((D.n0+D.n1:ℕ):ℤ)≤ spatialDegree k := native_determinant_degree_lower s p q r p2 q2 r2
    change D.W_F+1-5242875+2*(D.n0+D.n1)<469000 at width
    unfold t at kc
    clear * - kc hk width; omega
  have qc : (q.natDegree:ℤ)≤ t := by
    have hq := native_square_middle_q_degree bn qn d.q_square
    have ha := D.natDegree_gj_le 2
    have hb := D.natDegree_gj_le 1
    have lo := D.hWF_lo
    change 5242875≤ D.W_F+1 at lo
    change (D.gj 2).natDegree≤ D.W_F+1-5242875 at ha
    change (D.gj 1).natDegree≤ D.W_F+1-3145725 at hb
    unfold t; clear * - hq ha hb lo; omega
  have hi := upper s q r qn un (native_r_wronskian_degree_cap s r r2) qc ep
    (spatialDegree k) l (native_determinant_degree_lower s p q r p2 q2 r2) kc
  have hu : spatialDegree k+(spatialDegree Q+spatialDegree u)≤4*t-1048576 := by
    rw [spatialDegree_mul (nz _ qn) un] at hi; exact hi.1
  change (∑ x∈set,squarePolarAllowance D x)≤ l at slots
  rw [spatialDegree_mul (nz _ qn) un] at hi
  have ql : spatialDegree Q ≤ t := by unfold Q; rw [spatialDegree_algebraMap]; exact qc
  have hz : z ≤ t := by
    have lo := D.hWF_lo
    change 5242875 ≤ D.W_F+1 at lo
    unfold z t; clear * - zcap lo; omega
  by_cases matchCross : 285354*1000000 ≤ 1000000*t+2501795*(D.n0:ℤ)+1250811*(D.n1:ℤ)-
      1061750*(D.n3:ℤ)-56231*z
  · exact Or.inl (Or.inl matchCross)
  by_cases matchLead : 282027*1000000 ≤ 1000000*t+2486881*(D.n0:ℤ)+1243338*(D.n1:ℤ)-1104114*(D.n3:ℤ)-63521*z
  · exact Or.inl (Or.inr (Or.inl matchLead))
  right
  exact project t (spatialDegree k) (spatialDegree Q+spatialDegree u) l D.n0 D.n1 D.n3 z
    (by positivity) (by positivity) (by positivity)
    (by unfold t; norm_num [wY] at width; omega) hz (by simp [l])
    (by linarith only [h,slots]) (by linarith only [h₂,slots]) hu (by linarith only [h₃,slots,ql]) (by linarith only [h₄,slots,ql]) (lt_of_not_ge matchCross) (lt_of_not_ge matchLead) hi.2

end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.Square6430

