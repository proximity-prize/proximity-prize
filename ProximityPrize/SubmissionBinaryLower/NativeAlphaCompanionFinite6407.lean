import ProximityPrize.SubmissionBinaryLower.NativePlaceOddDegree6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaCompanionPlaces6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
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

noncomputable def NativeAlphaData.secondPhiPoleDegree {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : ℕ :=
  (ratModel (ext (A.secondPhi B))).denom.natDegree

theorem native_alpha_nonzero_phi_signed_bounds6430 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φn : A.secondPhi B≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let k := spatialDegree (nativeDeterminantValue p q r)
    let u := spatialDegree (nativeShiftedQuotient s q r)
    let pole : ℤ := A.secondPhiPoleDegree B
    let l : ℤ := (D.n0+D.n1:ℕ)
    let n₃ : ℤ := D.n3
    (A.P≠0 → -2*u+2*pole≤4*k+spatialDegree A.P+spatialDegree B.next+14*l-16*n₃) ∧
    (let z : ℤ := (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree;
     -u+2*pole+spatialDegree A.layer.next-2*spatialDegree B.next ≤
       3*k+10*l-12*n₃+((D.gj 2).natDegree:ℤ)-z) ∧
    (A.P=0 →
      let z : ℤ := (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree;
      -3*u+18*pole+max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z) ≤
        18*k+4*((D.gj 2).natDegree:ℤ)+6*spatialDegree B.next+60*l-72*n₃) := by
  let k := nativeDeterminantValue p q r
  let u := nativeShiftedQuotient s q r
  let a := planeMap (D.gj 2)
  let Φ := ext (A.secondPhi B)
  let pΦ := (ratModel Φ).denom.roots.toFinset
  let S₁ := support (ext k)∪support (ext u)
  let S₂ := support (ext B.next)∪(support (ext A.P)∪support (ext a))
  let lead := ((D.gj 2).map jK).roots.toFinset
  let S₃ := (pΦ∪alphaThreeSites D)∪((orderOneSites D∪lead)∪support (ext A.layer.next))
  let set := (S₁∪S₂)∪S₃
  have ck : support (ext k)⊆set :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cu : support (ext u)⊆set :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cf : support (ext B.next)⊆set :=
    Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cp : support (ext A.P)⊆set := Finset.subset_union_left.trans
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have ca : support (ext a)⊆set := Finset.subset_union_right.trans
    (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have c₃ : S₃⊆set := Finset.subset_union_right
  have ct : pΦ⊆set := Finset.subset_union_left.trans (Finset.subset_union_left.trans c₃)
  have cc : alphaThreeSites D⊆set := Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃)
  have co : orderOneSites D∪lead⊆set := Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃)
  have cl : support (ext A.layer.next)⊆set := Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃)
  have ks := sum_extension k (native_determinant_nonzero s p q r p2 q2 r2) set ck
  have us := sum_extension u (native_shifted_quotient_nonzero s p0 q r q2 r2) set cu
  have fs := sum_extension B.next B.next_ne set cf
  have ts := sum_neg_ord_eq_denom_degree Φ set ct
  have three := sum_three_credit D cap set cc
  have slots := sum_allowance_le D set
  have point (x : L) := native_alpha_nonzero_phi_places6430 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x
  have asum := sum_extension a (nz _ D.g2_ne_zero) set ca
  have asum' : (∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ) := by
    dsimp only [a] at asum
    rw [spatialDegree_algebraMap] at asum
    exact asum
  let z : ℤ := (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
  let odd (x : L) := ord x (ext a)%2
  have osum : (∑ x∈set,odd x)=z := by
    have h := reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set
      (Finset.subset_union_right.trans co)
    unfold z
    rw [h,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [odd,a]
    rw [extended_polynomial_order]; omega
  refine ⟨?_,?_,?_⟩
  · intro Pn
    have row (x : L) (_ : x∈set) :
        -2*ord x (ext u)+2*((-ord x Φ).toNat:ℤ)≤
          4*ord x (ext k)+ord x (ext A.P)+ord x (ext B.next)+14*squarePolarAllowance D x-16*alphaThreeCredit D x := by
      have z : ((-ord x Φ).toNat:ℤ)=max 0 (-ord x Φ) := by omega
      rw [z]
      exact (point x).1 Pn
    have sum := Finset.sum_le_sum row
    rw [Finset.sum_add_distrib,←Finset.mul_sum,us,←Finset.mul_sum,←Nat.cast_sum,ts,
      Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ←Finset.mul_sum,ks,sum_extension A.P Pn _ cp,fs,←Finset.mul_sum,←Finset.mul_sum,three] at sum
    change -2*spatialDegree u+2*((ratModel Φ).denom.natDegree:ℤ)≤_
    linarith only [sum,slots]
  · have row (x : L) (_ : x∈set) :
        -ord x (ext u)+2*((-ord x Φ).toNat:ℤ)+ord x (ext A.layer.next)-2*ord x (ext B.next) ≤
          3*ord x (ext k)+10*squarePolarAllowance D x-12*alphaThreeCredit D x+ord x (ext a)-odd x := by
      rw [show ((-ord x Φ).toNat:ℤ)=max 0 (-ord x Φ) by omega]
      exact (point x).2.1
    have sum := Finset.sum_le_sum row
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
      us,←Finset.mul_sum,←Nat.cast_sum,ts,sum_extension A.layer.next A.layer.next_ne _ cl,
      ←Finset.mul_sum,fs,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,←Finset.mul_sum,ks,←Finset.mul_sum,←Finset.mul_sum,three,asum',osum] at sum
    change -spatialDegree u+2*((ratModel Φ).denom.natDegree:ℤ)+spatialDegree A.layer.next-2*spatialDegree B.next ≤
      3*spatialDegree k+10*((D.n0+D.n1:ℕ):ℤ)-12*(D.n3:ℤ)+((D.gj 2).natDegree:ℤ)-z
    linarith only [sum,slots]
  · intro Pzero
    let b := orderOneCredit D
    let save (x : L) := max (4*b x) (b x+3*odd x)
    have bs : (∑ x∈set,b x)=(D.n1:ℤ) := sum_one_credit D set (Finset.subset_union_left.trans co)
    have lower : max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z) ≤ ∑ x∈set,save x := by
      rw [←bs,←osum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      exact max_le (Finset.sum_le_sum fun x _ => le_max_left _ _) (Finset.sum_le_sum fun x _ => le_max_right _ _)
    have row (x : L) (_ : x∈set) :
        -3*ord x (ext u)+18*((-ord x Φ).toNat:ℤ)+save x≤
          18*ord x (ext k)+4*ord x (ext a)+6*ord x (ext B.next)+60*squarePolarAllowance D x-
            72*alphaThreeCredit D x := by
      have z : ((-ord x Φ).toNat:ℤ)=max 0 (-ord x Φ) := by omega
      rw [z]
      exact (point x).2.2 Pzero
    have sum := Finset.sum_le_sum row
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,us,←Finset.mul_sum,←Nat.cast_sum,ts,
      Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ←Finset.mul_sum,ks,←Finset.mul_sum,asum',←Finset.mul_sum,fs,←Finset.mul_sum,←Finset.mul_sum,three] at sum
    change -3*spatialDegree u+18*((ratModel Φ).denom.natDegree:ℤ)+max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z) ≤ _
    linarith only [sum,slots,lower]

theorem native_alpha_nonzero_phi_signed_bounds {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φn : A.secondPhi B≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    let k := spatialDegree (nativeDeterminantValue p q r)
    let u := spatialDegree (nativeShiftedQuotient s q r)
    let pole : ℤ := A.secondPhiPoleDegree B
    let l : ℤ := (D.n0+D.n1:ℕ)
    let n₃ : ℤ := D.n3
    (A.P≠0 → -2*u+2*pole≤4*k+spatialDegree A.P+spatialDegree B.next+14*l-16*n₃) ∧
    (A.P=0 → -3*u+18*pole≤18*k+4*((D.gj 2).natDegree:ℤ)+6*spatialDegree B.next+60*l-72*n₃) := by
  have h := native_alpha_nonzero_phi_signed_bounds6430 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive
  refine ⟨h.1,?_⟩
  intro hz
  have row := h.2.2 hz
  exact le_trans (le_add_of_nonneg_right ((show (0:ℤ) ≤ 4*(D.n1:ℤ) by positivity).trans
    (le_max_left _ _))) row

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
