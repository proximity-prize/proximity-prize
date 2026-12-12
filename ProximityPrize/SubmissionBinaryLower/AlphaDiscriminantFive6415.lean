import ProximityPrize.SubmissionBinaryLower.AlphaDiscriminantFiveCases6415A
import ProximityPrize.SubmissionBinaryLower.AlphaDiscriminantFiveCases6415B
import ProximityPrize.SubmissionBinaryLower.AlphaDiscriminantFiveCases6415C
import ProximityPrize.SubmissionBinaryLower.AlphaDiscriminantFiveCases6415D
import ProximityPrize.SubmissionBinaryLower.AlphaDiscriminantFiveCases6415E
import ProximityPrize.SubmissionBinaryLower.AlphaDiscriminantFiveCases6415F
import ProximityPrize.SubmissionBinaryLower.AlphaDiscriminantThree6415
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4900

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)

set_option linter.unusedVariables false
private theorem five_signed_local_6415 (node i c o g a h y m k P Q C loss R : ℤ)
    (site : i=0 ∨ i=1)
    (orders : -i   ≤   o ∧ 0   ≤   g ∧ 0   ≤   a ∧ -i   ≤   h ∧
      a+h=2*o+y ∧ 0   ≤   y ∧ y   ≤   1)
    (plane : let th := o+2*g
             0   ≤   m ∧ m   ≤   2*th ∧ 2*((m+1)/2)-2*i+4*c   ≤   k ∧
               loss   ≤   max 0 (2*m-th)+2*i)
    (payers : 0   ≤   P ∧ o/2   ≤   P ∧ o/2   ≤   Q ∧
      o/2+(P-o/2)/2   ≤   C ∧ o/2+(Q-o/2)/2   ≤   C)
    (pole : let th := o+2*g
            let e := (m+1)/2
            th < m → th-m-i-a = 2*R ∧
              g-i-R-(max 0 (th-e-h-i)+1)/2   ≤   P ∧
              o+g-a-R-(max 0 (th-e-a)+1)/2   ≤   Q)
    (tri : c=0 ∨ (c=1 ∧ i=0 ∧ a=1 ∧ 2  ≤  h ∧ (o+2*g<m → m+4  ≤  2*(o+2*g))))
    (nod : node=0 ∨ node=1)
    (py : (o+y)%2=1 → 2*P=o+y-1)
    (qy : (o+node)%2=1 → 2*Q=o+node-1)
    (branch : y=1 → node=1 → 1 ≤ g)
    (triOrd : o+2*g-loss=k ∨ 2*a+4*R=k ∨ o+2*g-loss ≤ k)
    (pLower : (o+y)/2 ≤ P)
    (minOrd : min (o+2*g-loss) (2*a+4*R) ≤ k ∧
      min (o+2*g-loss) k ≤ 2*a+4*R ∧ min k (2*a+4*R) ≤ o+2*g-loss) :
    5*loss ≤ 5*k+4*P+3*C+22*i-27*c := by
  dsimp only at plane pole
  obtain ⟨ho,hg,ha,hh,hao,hy,hy'⟩ := orders
  obtain ⟨hm,hmt,hk,hl⟩ := plane
  obtain ⟨hp,hpo,hqo,hcp,hcq⟩ := payers
  have cc : 0 ≤ c := by clear * - tri; rcases tri with h|⟨h,_,_,_,_⟩ <;> omega
  have ii : 0 ≤ i := by clear * - site; omega
  have iu : i ≤ 1 := by clear * - site; omega
  have en : 0 ≤ node := by clear * - nod; omega
  have eu : node ≤ 1 := by clear * - nod; omega
  have al : loss ≤ 2*i ∨ loss ≤ 2*m-(o+2*g)+2*i := by
    clear * - hl
    rw [Int.max_def] at hl
    split_ifs at hl <;> omega
  have pun : (o+y)%2=0 ∨ 2*P=o+y-1 := by
    clear * - py
    by_cases hh : (o+y)%2=1
    · right; exact py hh
    · left; omega
  have qun : (o+node)%2=0 ∨ 2*Q=o+node-1 := by
    clear * - qy
    by_cases hh : (o+node)%2=1
    · right; exact qy hh
    · left; omega
  have bcase : y ≤ 0 ∨ node ≤ 0 ∨ 1 ≤ g := by
    clear * - branch hy' eu
    by_cases h : y=1
    · by_cases j : node=1
      · exact Or.inr (Or.inr (branch h j))
      · omega
    · omega
  obtain ⟨min₁,min₂,min₃⟩ := minOrd
  rw [min_le_iff] at min₁ min₂ min₃
  by_contra! bad
  rcases tri with cz | ⟨cz, iz, az, hlarge, special⟩
  · by_cases dp : o+2*g<m
    · obtain ⟨rval, payP, payQ⟩ := pole dp
      have pl : g-i-R ≤ P ∨ 2*(g-i-R-P) ≤ o+2*g-(m+1)/2-h-i+1 := by
        clear * - payP
        rw [Int.max_def] at payP
        split_ifs at payP <;> omega
      have ql : o+g-a-R ≤ Q ∨ 2*(o+g-a-R-Q) ≤ o+2*g-(m+1)/2-a+1 := by
        clear * - payQ
        rw [Int.max_def] at payQ
        split_ifs at payQ <;> omega
      rcases pun with t25x0 | t25x1
      · rcases qun with t26x0 | t26x1
        · rcases min₂ with t27x0 | t27x1
          · rcases al with t28x0 | t28x1
            · exact discriminant_five_case_6415_0 node i c o g a h y m k P Q C loss R hmt dp rval t27x0 t28x0
            · rcases pl with t29x0 | t29x1
              · rcases ql with t30x0 | t30x1
                · rcases bcase with t31x0 | t31x1 | t31x2
                  · exact discriminant_five_case_6415_1 node i c o g a h y m k P Q C loss R ha hy hmt hk hpo hcq ii bad cz rval t25x0 t28x1 t29x0 t30x0 t31x0
                  · exact discriminant_five_case_6415_2 node i c o g a h y m k P Q C loss R ha hy hmt hk hcq pLower ii en bad cz rval t26x0 t28x1 t29x0 t30x0 t31x1
                  · exact discriminant_five_case_6415_3 node i c o g a h y m k P Q C loss R ha hmt hk hcq ii bad cz rval t28x1 t29x0 t30x0 t31x2
                · rcases bcase with t31x0 | t31x1 | t31x2
                  · exact discriminant_five_case_6415_4 node i c o g a h y m k P Q C loss R ha hy hmt hk hpo hcq ii bad cz rval t25x0 t28x1 t29x0 t30x1 t31x0
                  · exact discriminant_five_case_6415_5 node i c o g a h y m k P Q C loss R ha hmt hk hpo hcq ii en bad cz rval t26x0 t28x1 t29x0 t30x1 t31x1
                  · exact discriminant_five_case_6415_6 node i c o g a h y m k P Q C loss R ha hmt hk hcq ii bad cz rval t28x1 t29x0 t30x1 t31x2
              · rcases ql with t30x0 | t30x1
                · rcases bcase with t31x0 | t31x1 | t31x2
                  · exact discriminant_five_case_6415_7 node i c o g a h y m k P Q C loss R ha hh hao hy hmt hk hcq ii bad cz dp rval t25x0 t28x1 t29x1 t30x0
                  · exact discriminant_five_case_6415_8 node i c o g a h y m k P Q C loss R ha hh hao hy hmt hk hcq ii bad cz dp rval t25x0 t28x1 t29x1 t30x0
                  · exact discriminant_five_case_6415_9 node i c o g a h y m k P Q C loss R ha hh hmt hk hcq ii bad cz rval t28x1 t29x1 t30x0 t31x2
                · exact discriminant_five_case_6415_10 node i c o g a h y m k P Q C loss R ha hh hao hy hmt hk hcq ii bad cz dp rval t25x0 t28x1 t29x1 t30x1
          · exact discriminant_five_case_6415_11 node i c o g a h y m k P Q C loss R hmt hk cc dp rval t27x1
        · rcases min₂ with t27x0 | t27x1
          · rcases al with t28x0 | t28x1
            · exact discriminant_five_case_6415_12 node i c o g a h y m k P Q C loss R hmt dp rval t27x0 t28x0
            · rcases pl with t29x0 | t29x1
              · rcases ql with t30x0 | t30x1
                · exact discriminant_five_case_6415_13 node i c o g a h y m k P Q C loss R hg hmt hk hcp ii eu bad cz dp rval t26x1 t28x1 t29x0 t30x0
                · exact discriminant_five_case_6415_14 node i c o g a h y m k P Q C loss R hmt ii eu dp rval t26x1 t30x1
              · rcases ql with t30x0 | t30x1
                · exact discriminant_five_case_6415_15 node i c o g a h y m k P Q C loss R hh hao hy hmt hk hcp ii eu bad cz dp rval t26x1 t28x1 t29x1 t30x0
                · exact discriminant_five_case_6415_16 node i c o g a h y m k P Q C loss R hmt ii eu dp rval t26x1 t30x1
          · exact discriminant_five_case_6415_17 node i c o g a h y m k P Q C loss R hmt hk cc dp rval t27x1
      · rcases min₂ with t26x0 | t26x1
        · rcases al with t27x0 | t27x1
          · exact discriminant_five_case_6415_18 node i c o g a h y m k P Q C loss R hmt dp rval t26x0 t27x0
          · rcases pl with t28x0 | t28x1
            · rcases ql with t29x0 | t29x1
              · rcases qun with t30x0 | t30x1
                · rcases bcase with t31x0 | t31x1 | t31x2
                  · exact discriminant_five_case_6415_19 node i c o g a h y m k P Q C loss R hg ha hk hcq iu bad cz rval t25x1 t27x1 t28x0 t29x0 t31x0
                  · exact discriminant_five_case_6415_20 node i c o g a h y m k P Q C loss R hg ha hmt hk hcq ii en bad cz rval t27x1 t28x0 t29x0 t30x0 t31x1
                  · exact discriminant_five_case_6415_21 node i c o g a h y m k P Q C loss R ha hy' hk hcq iu bad cz rval t25x1 t27x1 t28x0 t29x0 t31x2
                · exact discriminant_five_case_6415_22 node i c o g a h y m k P Q C loss R hg hy' eu dp rval t25x1 t28x0 t29x0 t30x1
              · rcases qun with t30x0 | t30x1
                · rcases bcase with t31x0 | t31x1 | t31x2
                  · exact discriminant_five_case_6415_23 node i c o g a h y m k P Q C loss R hg ha hk hcq iu bad cz rval t25x1 t27x1 t28x0 t29x1 t31x0
                  · exact discriminant_five_case_6415_24 node i c o g a h y m k P Q C loss R ha hmt hk hpo hcq ii en bad cz rval t27x1 t28x0 t29x1 t30x0 t31x1
                  · exact discriminant_five_case_6415_25 node i c o g a h y m k P Q C loss R ha hy' hk hcq iu bad cz rval t25x1 t27x1 t28x0 t29x1 t31x2
                · exact discriminant_five_case_6415_26 node i c o g a h y m k P Q C loss R hmt ii eu dp rval t29x1 t30x1
            · exact discriminant_five_case_6415_27 node i c o g a h y m k P Q C loss R hao hmt dp rval t25x1 t28x1
        · exact discriminant_five_case_6415_28 node i c o g a h y m k P Q C loss R hmt hk cc dp rval t26x1
    · have shallow : m ≤ o+2*g := by clear * - dp; omega
      rcases al with t24x0 | t24x1
      · rcases min₁ with t25x0 | t25x1
        · exact discriminant_five_case_6415_29 node i c o g a h y m k P Q C loss R ho hm hmt hpo hcp iu bad cz t24x0 t25x0
        · rcases min₂ with t26x0 | t26x1
          · exact discriminant_five_case_6415_30 node i c o g a h y m k P Q C loss R ho hm hmt hpo hcp iu bad cz t24x0 t25x1 t26x0
          · exact discriminant_five_case_6415_31 node i c o g a h y m k P Q C loss R ha hh hao hy' hm hk hp hcp ii bad cz t24x0 t25x1 t26x1
      · rcases pun with t25x0 | t25x1
        · rcases min₂ with t26x0 | t26x1
          · rcases min₃ with t27x0 | t27x1
            · exact discriminant_five_case_6415_32 node i c o g a h y m k P Q C loss R ha hh hao hk hp hcp pLower ii bad cz shallow t24x1 t25x0
            · exact discriminant_five_case_6415_33 node i c o g a h y m k P Q C loss R ha hh hao hk hpo hcp pLower ii bad cz shallow t24x1 t26x0 t27x1
          · rcases min₃ with t27x0 | t27x1
            · exact discriminant_five_case_6415_34 node i c o g a h y m k P Q C loss R ha hh hao hk hpo hcp pLower ii bad cz shallow t24x1 t25x0
            · exact discriminant_five_case_6415_35 node i c o g a h y m k P Q C loss R ha hh hao hy hm hk hqo hcq pLower ii bad cz t24x1 t26x1 t27x1
        · exact discriminant_five_case_6415_36 node i c o g a h y m k P Q C loss R hy' hk hp hcp ii bad cz shallow t24x1 t25x1
  · by_cases dp : o+2*g<m
    · obtain ⟨rval, payP, payQ⟩ := pole dp
      have big := special dp
      have pl : g-i-R ≤ P ∨ 2*(g-i-R-P) ≤ o+2*g-(m+1)/2-h-i+1 := by
        clear * - payP
        rw [Int.max_def] at payP
        split_ifs at payP <;> omega
      have ql : o+g-a-R ≤ Q ∨ 2*(o+g-a-R-Q) ≤ o+2*g-(m+1)/2-a+1 := by
        clear * - payQ
        rw [Int.max_def] at payQ
        split_ifs at payQ <;> omega
      rcases min₂ with t29x0 | t29x1
      · rcases min₃ with t30x0 | t30x1
        · exact discriminant_five_case_6415_37 node i c o g a h y m k P Q C loss R hk cz big dp rval t29x0 t30x0
        · rcases pl with t31x0 | t31x1
          · rcases ql with t32x0 | t32x1
            · exact discriminant_five_case_6415_38 node i c o g a h y m k P Q C loss R hg hk hcq ii bad cz az big rval t30x1 t31x0 t32x0
            · exact discriminant_five_case_6415_39 node i c o g a h y m k P Q C loss R hg hk hcq ii bad cz az big rval t30x1 t31x0 t32x1
          · exact discriminant_five_case_6415_40 node i c o g a h y m k P Q C loss R hao hy hk hcp ii bad cz az hlarge big dp rval t30x1 t31x1
      · exact discriminant_five_case_6415_41 node i c o g a h y m k P Q C loss R hk cz big dp rval t29x1
    · have shallow : m ≤ o+2*g := by clear * - dp; omega
      rcases al with t27x0 | t27x1
      · rcases pun with t28x0 | t28x1
        · rcases min₁ with t29x0 | t29x1
          · rcases min₂ with t30x0 | t30x1
            · rcases min₃ with t31x0 | t31x1
              · exact discriminant_five_case_6415_42 node i c o g a h y m k P Q C loss R hao hm hk hpo hcp pLower bad cz iz az hlarge t27x0 t28x0 t29x0 t31x0
              · exact discriminant_five_case_6415_43 node i c o g a h y m k P Q C loss R hao hy hm hk hcp pLower bad cz iz az hlarge t27x0 t28x0 t30x0 t31x1
            · rcases min₃ with t31x0 | t31x1
              · exact discriminant_five_case_6415_44 node i c o g a h y m k P Q C loss R hao hy hm hk hcp pLower bad cz iz az hlarge t27x0 t28x0 t29x0 t31x0
              · exact discriminant_five_case_6415_45 node i c o g a h y m k P Q C loss R hao hm hk hpo hcp pLower ii bad cz az hlarge t27x0 t28x0 t29x0 t30x1 t31x1
          · rcases min₂ with t30x0 | t30x1
            · rcases min₃ with t31x0 | t31x1
              · exact discriminant_five_case_6415_46 node i c o g a h y m k P Q C loss R hao hy hm hk hcp pLower bad cz iz az hlarge t27x0 t29x1 t30x0 t31x0
              · rcases qun with t32x0 | t32x1
                · rcases bcase with t33x0 | t33x1 | t33x2
                  · exact discriminant_five_case_6415_47 node i c o g a h y m k P Q C loss R hh hao hy hm hk hcp pLower bad cz iz az t27x0 t28x0 t33x0
                  · exact discriminant_five_case_6415_48 node i c o g a h y m k P Q C loss R hao hy hm hk hcp pLower ii en bad cz az hlarge t27x0 t28x0 t32x0 t33x1
                  · exact discriminant_five_case_6415_49 node i c o g a h y m k P Q C loss R hao hy' hcp pLower bad cz iz az hlarge t27x0 t28x0 t29x1 t30x0 t33x2
                · rcases bcase with t33x0 | t33x1 | t33x2
                  · exact discriminant_five_case_6415_50 node i c o g a h y m k P Q C loss R hh hao hy hm hk hcp pLower bad cz iz az t27x0 t28x0 t33x0
                  · exact discriminant_five_case_6415_51 node i c o g a h y m k P Q C loss R hao hy hm hk hcp pLower ii bad cz az hlarge t27x0 t28x0 t30x0 t31x1
                  · exact discriminant_five_case_6415_52 node i c o g a h y m k P Q C loss R hao hy' hcp pLower bad cz iz az hlarge t27x0 t28x0 t29x1 t30x0 t33x2
            · exact discriminant_five_case_6415_53 node i c o g a h y m k P Q C loss R hao hy hm hk hcp pLower bad cz iz az hlarge t27x0 t29x1 t30x1
        · exact discriminant_five_case_6415_54 node i c o g a h y m k P Q C loss R hao hy' hm hk hpo hcp ii bad cz az hlarge t27x0 t28x1
      · rcases min₂ with t28x0 | t28x1
        · rcases pun with t29x0 | t29x1
          · exact discriminant_five_case_6415_55 node i c o g a h y m k P Q C loss R hao hy hk hcp pLower ii bad cz az hlarge shallow t27x1 t29x0
          · rcases min₃ with t30x0 | t30x1
            · exact discriminant_five_case_6415_56 node i c o g a h y m k P Q C loss R hg hao hy hk hcp ii bad cz az hlarge t27x1 t29x1 t30x0
            · exact discriminant_five_case_6415_57 node i c o g a h y m k P Q C loss R hao hy' hk hpo hqo hcq ii bad cz az hlarge shallow t27x1 t29x1
        · rcases min₃ with t29x0 | t29x1
          · exact discriminant_five_case_6415_58 node i c o g a h y m k P Q C loss R hao hy' hm hk hp hcp ii bad cz az hlarge t27x1 t29x0
          · exact discriminant_five_case_6415_59 node i c o g a h y m k P Q C loss R hao hy' hm hk hp hcp ii bad cz az hlarge t27x1 t28x1 t29x1

private noncomputable def support (u : G) : Finset L :=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset

private theorem sum_extension (u : E) (un : u≠0) (s : Finset L) (h : support (ext u)⊆s) :
    (∑ x∈s,ord x (ext u))=spatialDegree u := by
  rw [sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un

/-- The local order inequality summed over the full signed supports. -/
theorem discriminant_five_degree_6415 {D : KerD45Data} {s : KerD45Syzygy D}
    {p q : K[X]} {R T : E} (A : NativeAlphaData s p q R T)
    (p0 : s.P0≠0) (bn : D.gj 1≠0) (qn : q≠0) (r : K[X])
    (p2 : p^2=(D.gj 2*D.gj 0).derivative)
    (q2 : q^2=(D.gj 2*D.gj 1).derivative) (r2 : r^2=(D.gj 1*D.gj 0).derivative)
    (Rn : R≠0) (norm : (D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (Cn : A.discriminant≠0) (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i, D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) :
    -5*spatialDegree (nativeShiftedQuotient s q r) ≤
      5*spatialDegree (nativeDeterminantValue p q r)+4*spatialDegree A.P+
        3*spatialDegree A.discriminant+22*((D.n0+D.n1:ℕ):ℤ)-27*(D.n3:ℤ) := by
  classical
  let u := nativeShiftedQuotient s q r
  let k := nativeDeterminantValue p q r
  let ab := support (ext u)∪support (ext k)
  let cd := support (ext A.P)∪support (ext A.discriminant)
  let sites := (ab∪cd)∪alphaThreeSites D
  have a : support (ext u)⊆sites := (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have b : support (ext k)⊆sites := (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have c : support (ext A.P)⊆sites := (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left
  have e : support (ext A.discriminant)⊆sites := (Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left
  have f : alphaThreeSites D⊆sites := Finset.subset_union_right
  have rule : DiscriminantPlaceRule6415 (fun i c k P C loss => 5*loss ≤ 5*k+4*P+3*C+22*i-27*c) := five_signed_local_6415
  have localOrder (x : L) := physical_discriminant_order_6415 _ rule A p0 bn qn r p2 q2 r2 Rn norm Cn cap primitive x
  have h := Finset.sum_le_sum (s:=sites) (fun x _ => localOrder x)
  change (∑ x∈sites,5*(-ord x (ext u))) ≤ ∑ x∈sites,(5*ord x (ext k)+4*ord x (ext A.P)+
    3*ord x (ext A.discriminant)+22*squarePolarAllowance D x-27*alphaThreeCredit D x) at h
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_neg_distrib] at h
  rw [sum_extension u (native_shifted_quotient_nonzero s p0 q r q2 r2) sites a,
    sum_extension k (native_determinant_nonzero s p q r p2 q2 r2) sites b,
    sum_extension _ (A.P_ne_of_discriminant_ne Cn) sites c,
    sum_extension _ Cn sites e, sum_three_credit D cap sites f] at h
  have sl := sum_allowance_le D sites
  dsimp only [u,k] at h
  push_cast at sl ⊢
  linarith only [sl,h]
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
