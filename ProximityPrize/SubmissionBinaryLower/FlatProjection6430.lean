import ProximityPrize.SubmissionBinaryLower.FlatLeading6430
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2200000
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

private noncomputable def support (u : G) : Finset L :=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset

private theorem sum_extension (u : E) (un : u≠0) (s : Finset L) (h : support (ext u)⊆s) :
    (∑ x∈s,ord x (ext u))=spatialDegree u := by
  rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un


private theorem flat_project (t a k e φ ε z v l n0 n1 ρ : ℤ)
    (p : l=n0+n1) (n0p : 0≤ n0) (n1p : 0≤ n1) (vp : 0≤ v) (zp : 0≤ z)
    (aCap : a≤ t) (ecap : 0≤ε) (kcap : k+ε+5≤2*t)
    (phiCap : 2*φ+ε+3≤2*t) (Rlo : 524288+4*v≤ρ+k+3*l)
    (pole : 2*a+4*ρ≤ max k e)
    (cmp : e≤φ+t-4 ∨ e≤2*φ+2*ε-2)
    (comb : 2097152+2*φ+8*v+z≤2*e+2*k+8*l+a) :
    286057*1000000 ≤ 1000000*t+2501795*n0+1250811*n1-1061750*v-56231*z := by
  rcases le_max_iff.mp pole with h|h <;> rcases cmp with h'|h' <;> linarith

theorem flat_objective6430 {D : KerD45Data}
    (s : KerD45Syzygy D) (p0 : s.P0≠0)
    (p q r : K[X]) (qn : q≠0)
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (On : rationalOdd (nativeBetaCoefficient D)≠0)
    (qd : q.derivative=0) (prod : nativeDifferentiatedProduct D q=0)
    (R T : E) (Tn : T≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<471100)
    (gateI : 3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+(D.n3:ℤ))
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    CrossObjective6430 D := by
  unfold CrossObjective6430
  left
  let t : ℤ := (D.W_F:ℤ)-5242874
  let l : ℤ := (D.n0+D.n1:ℕ)
  let a : ℤ := (D.gj 2).natDegree
  let Kd := nativeDeterminantValue p q r
  let k := spatialDegree Kd
  let E₀ := planeMap q*nativeShiftedQuotient s q r
  let e := spatialDegree E₀
  let ε := max 0 (spatialDegree (planeValue s)-wY)
  let φ := spatialDegree (rationalOdd (nativeBetaCoefficient D))
  let ρ := spatialDegree R
  have bn : D.gj 1≠0 := fun z => p0 (native_P0_zero_of_middle_zero s z)
  have w0 : 5242874≤ D.W_F := by
    have h := D.hWF_lo
    change 5242875≤ D.W_F+1 at h
    omega
  have w : (wY:ℤ)=1048575 := by decide
  have qdeg := native_nonsquare_q_degree bn q qn q2 width On
  have uN := native_shifted_quotient_nonzero s p0 q r q2 r2
  have kN : Kd≠0 := native_determinant_nonzero s p q r p2 q2 r2
  have EN : E₀≠0 := mul_ne_zero (nz _ qn) uN
  have phiCap : 2*φ+ε+3≤2*t := by
    have u := native_wronskian_cap_with_excess s 2 1 q qn q2
    change 2*(q.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
    change (q.natDegree:ℤ)=1048576+φ at qdeg
    unfold t
    omega
  have kcap : k+ε+5≤2*t := by
    have h := native_wronskian_quotient_cap s kN p2 q2 r2
    change k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at h
    unfold t
    omega
  have aCap : a≤ t := by
    have e := D.natDegree_gj_le 2
    change (D.gj 2).natDegree≤ D.W_F+1-5242875 at e
    unfold a t
    omega
  have ⟨Rn,Rlo⟩ := native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
  have Rlo' : 524288+4*(D.n3:ℤ)≤ρ+k+3*l := Rlo
  have loss : (1048576+φ)-e= -spatialDegree (nativeShiftedQuotient s q r) := by
    unfold e E₀
    rw [spatialDegree_mul (nz _ qn) uN,spatialDegree_algebraMap,qdeg]
    ring
  have rcap := native_r_wronskian_degree_cap s r r2
  have cmp := native_shifted_degree_max s q r qn uN qdeg rcap
  have polar := native_polar_degree_comparison s p q r p2 q2 r2 R T Rn norm
  let u := nativeShiftedQuotient s q r
  let a₀ := planeMap (D.gj 2)
  let lead := ((D.gj 2).map jK).roots.toFinset
  let set := (support (ext Kd) ∪ support (ext u)) ∪
      (support (ext a₀) ∪ (lead ∪ threePolarNodes D))
  have ks := sum_extension Kd kN set (Finset.subset_union_left.trans Finset.subset_union_left)
  have us := sum_extension u uN set (Finset.subset_union_right.trans Finset.subset_union_left)
  have ca : support (ext a₀)⊆set := Finset.subset_union_left.trans Finset.subset_union_right
  have co : lead ∪ threePolarNodes D⊆set := Finset.subset_union_right.trans Finset.subset_union_right
  have three := sum_threeSiteIndicator_eq D cap set (Finset.subset_union_right.trans co)
  have slots := sum_allowance_le D set
  have asum := sum_extension a₀ (nz _ D.g2_ne_zero) set ca
  have asum' : (∑ x∈set,ord x (ext a₀))=((D.gj 2).natDegree:ℤ) := by
    dsimp only [a₀] at asum
    rw [spatialDegree_algebraMap] at asum
    exact asum
  let z : ℤ := (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
  let odd (x : L) := ord x (ext a₀)%2
  have osum : (∑ x∈set,odd x)=z := by
    have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set
      (Finset.subset_union_left.trans co)
    unfold z
    rw [h,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [odd,a₀]
    rw [extended_polynomial_order]; omega
  have row (x : L) (_ : x∈set) :
      8*threeSiteIndicator D x+odd x ≤ 2*ord x (ext Kd)+2*ord x (ext u)+
        8*squarePolarAllowance D x+ord x (ext a₀) := by
    let J := ext (nativePolarQuotient s p q)
    let i := squarePolarAllowance D x
    have al : 2*max 0 (-ord x J)≤ ord x (ext a₀)-odd x+2*i :=
      flat_leading6430 s bn p q r qn p2 q2 r2 On qd prod R T norm cap x
    have aa : 0≤ ord x (ext a₀) := by unfold a₀; rw [extended_polynomial_order]; positivity
    have ii : i=0 ∨ i=1 := by unfold i squarePolarAllowance; split <;> simp
    change 8*threeSiteIndicator D x+odd x ≤ 2*ord x (ext Kd)+2*ord x (ext u)+8*i+ord x (ext a₀)
    by_cases tr : x∈threePolarNodes D
    · have ht : threeSiteIndicator D x=1 := if_pos tr
      have h : 4≤ ord x (ext Kd)+max 0 (-ord x J)+ord x (ext u) :=
        companion_three6430 s p0 bn p q r qn p2 q2 r2 cap primitive x tr
      clear * - al ii ht h
      omega
    have ht : threeSiteIndicator D x=0 := if_neg tr
    have h : -4*i≤ ord x (ext Kd)+max 0 (-ord x J)+ord x (ext u) :=
      (native_general_companion_places s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x).1
    rcases ii with i0|i1
    · clear * - al h i0 ht
      omega
    by_cases jp : ord x J < 0
    · have h' : -3≤ ord x (ext Kd)+(-ord x J)+ord x (ext u) :=
        native_general_companion_place_low_neg_J s p0 p q r qn p2 q2 r2 x i1 jp
      clear * - al h' i1 jp ht
      omega
    · clear * - h aa ht jp i1
      unfold odd at *
      omega
  have summed := Finset.sum_le_sum row
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,ks,us,asum',osum,three] at summed
  change 8*(D.n3:ℤ)+z ≤ 2*k+2*spatialDegree u+8*(∑ x∈set,squarePolarAllowance D x)+a at summed
  have combo : 2097152+2*φ+8*(D.n3:ℤ)+z≤2*e+2*k+8*l+a := by
    change (∑ x∈set,squarePolarAllowance D x) ≤ l at slots
    change (1048576+φ)-e= -spatialDegree u at loss
    linarith only [summed,slots,loss]
  exact flat_project t a k e φ ε z D.n3 l D.n0 D.n1 ρ (by simp [l])
    (by positivity) (by positivity) (by positivity) (by unfold z; positivity)
    aCap (le_max_left _ _) kcap phiCap Rlo' polar cmp combo

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
