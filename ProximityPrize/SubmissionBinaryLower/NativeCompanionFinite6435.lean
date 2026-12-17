import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6435
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35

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

private noncomputable def support (u : G) : Finset L :=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset

private theorem sum_extension (u : E) (un : u≠0) (s : Finset L) (h : support (ext u)⊆s) :
    (∑ x∈s,ord x (ext u))=spatialDegree u := by
  rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un

theorem total {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (Tn : T≠0) (Φn : A.secondPhi B≠0)
    (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<477961)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (Pn : A.P≠0) :
    let k := spatialDegree (nativeDeterminantValue p q r)-4*(D.n3:ℤ)
    let l := -spatialDegree (nativeShiftedQuotient s q r)
    let pole : ℤ := A.secondPhiPoleDegree B
    let i : ℤ := (D.n0+D.n1:ℕ)
    let a : ℤ := (D.gj 2).natDegree
    let d := spatialDegree B.next
    let o := spatialDegree A.layer.next
    let b : ℤ := D.n1
    let z : ℤ := (B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
    ∃ t : Case, (t=.logarithm → rationalDerivative (ext R*ext T)=0) ∧ 0 ≤ score t k l pole a d o z i b (spatialDegree A.P)
      (t.cap (NativeAlphaData.bound4 D s-2097152)) ∧
      0 ≤ scoreB t k l pole a d o z i b (spatialDegree A.P)
      (t.cap (NativeAlphaData.bound4 D s-2097152)) := by
  obtain ⟨t,v,vn,prod,bound,vpoint⟩ := normalized35 A p0 qn r p2 q2 r2 Rn Tn norm
  let k := nativeDeterminantValue p q r
  let u := nativeShiftedQuotient s q r
  let a := planeMap (D.gj 2)
  let Φ := ext (A.secondPhi B)
  let pΦ := (ratModel Φ).denom.roots.toFinset
  let S₁ := support (ext k)∪support (ext u)
  let S₂ := support (ext B.next)∪(support (ext A.P)∪support (ext a))
  let lead := ((D.gj 2).map jK).roots.toFinset
  let S₃ := (pΦ∪alphaThreeSites D)∪((orderOneSites D∪lead)∪support (ext A.layer.next))
  let S₄ := support v
  let set := (S₁∪S₂)∪(S₃∪S₄)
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
  have c₃ : S₃⊆set := Finset.subset_union_left.trans Finset.subset_union_right
  have c₄ : S₄⊆set := Finset.subset_union_right.trans Finset.subset_union_right
  have cv : support v⊆set := c₄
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
  have point (x : L) := site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive Pn x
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
  let b := orderOneCredit D
  have bs : (∑ x∈set,b x)=(D.n1:ℤ) := sum_one_credit D set (Finset.subset_union_left.trans co)
  have ls := sum_extension A.layer.next A.layer.next_ne _ cl
  let pole (x : L) := ((-ord x Φ).toNat:ℤ)
  have zs : (∑ x∈set,pole x)=((A.secondPhiPoleDegree B):ℤ) := by
    dsimp only [pole]
    rw [← Nat.cast_sum,ts]
    rfl
  have pn (x : L) : pole x=max 0 (-ord x Φ) := by dsimp only [pole]; omega
  let val (x : L) := ord x (ext k)-4*alphaThreeCredit D x
  have vs : (∑ x∈set,val x)=spatialDegree k-4*(D.n3:ℤ) := by
    dsimp only [val]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,ks,three]
  refine ⟨t,prod,?_⟩
  have ps := sum_extension A.P Pn _ cp
  have dv : (∑ x∈set,ord x v) = spatialDegree v :=
    sum_ord_eq_intDegree v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
  have row (x : L) (_ : x∈set) :
      0 ≤ score t (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
        (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x)
        (ord x (ext A.P)) (ord x v) ∧
      0 ≤ scoreB t (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
        (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x)
        (ord x (ext A.P)) (ord x v) := by
    obtain ⟨ke,pt⟩ := vpoint x
    rw [pn]
    exact point x t _ ke pt
  have total := Finset.sum_nonneg (fun x hx => (row x hx).1)
  have totalB := Finset.sum_nonneg (fun x hx => (row x hx).2)
  change 0 ≤ score t (spatialDegree k-4*(D.n3:ℤ)) (-spatialDegree u) (A.secondPhiPoleDegree B)
    (D.gj 2).natDegree (spatialDegree B.next) (spatialDegree A.layer.next) z
    ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (spatialDegree A.P)
    (t.cap (NativeAlphaData.bound4 D s-2097152)) ∧
      0 ≤ scoreB t (spatialDegree k-4*(D.n3:ℤ)) (-spatialDegree u) (A.secondPhiPoleDegree B)
    (D.gj 2).natDegree (spatialDegree B.next) (spatialDegree A.layer.next) z
    ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (spatialDegree A.P)
    (t.cap (NativeAlphaData.bound4 D s-2097152))
  cases t <;>
    simp only [score,scoreB,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      ← Finset.mul_sum,vs,us,zs,asum',fs,ls,osum,bs,ps,dv] at total totalB ⊢ <;>
    constructor <;> linarith only [total,totalB,slots,bound]

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
