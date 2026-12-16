import ProximityPrize.SubmissionLower.Proof07Prefix

/-! A tight bound for a truncated four-variable box. The affine extension
from b ≥ j counts a negative fibre exactly when the three nonconstant
exponents sum to at least b+2. Its absolute error then fits in a simplex
of side j-b-2. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
namespace Koala6979.Part41
noncomputable section
open Finset MvPolynomial
open Koala6978.Jet4.Subcase2bCore
open Proof07.Prefix (rectFast rect_eq simplexFast choose_eq)
open Part27
def extent89 (q:Quad):ℕ:=q.2.2.2+q.2.2.1+q.2.1+q.1
def tight89 (x y z:ℕ):Finset Quad:=(rectangle x y z).filter (fun q=>extent89 q≤x)
def pad89 (n y z:ℕ):Finset Quad:=
  (range (min z (y / 3) + 1)).sigma fun d =>
    (range ((y - 3*d) / 2 + 1)).sigma fun c =>
      (range (y - 3*d - 2*c + 1)).sigma fun _ =>range n
theorem pad_mem89 (a b c d n y z:ℕ):
    (⟨d,c,b,a⟩:Quad)∈pad89 n y z↔a<n∧b+2*c+3*d≤y∧d≤z:=by
  simp only [pad89,mem_sigma,mem_range]
  omega
theorem pad_size89 (n y z:ℕ):
    (rectangle (y+n) y z).card=(rectangle y y z).card+(pad89 n y z).card:=by
  simp only [rectangle,pad89,card_sigma,card_range,max_self,max_eq_left (show y ≤ y+n by omega)]
  rw [←sum_add_distrib]
  refine sum_congr rfl ?_
  intro d hd
  rw [←sum_add_distrib]
  refine sum_congr rfl ?_
  intro c hc
  rw [←sum_add_distrib]
  refine sum_congr rfl ?_
  intro b hb
  simp only [mem_range] at hd hc hb
  omega

theorem pad_scale89 (n y z:ℕ):
    (pad89 n y z).card=n*(pad89 1 y z).card:=by
  simp only [pad89,card_sigma,card_range,mul_sum,mul_one]

def trim89 (x y z:ℕ):ℕ:=(y-x)*(rectFast (y+1) y z-rectFast y y z)
theorem trim89_eq (x y z:ℕ):trim89 x y z=(pad89 (y-x) y z).card:=by
  rw [pad_scale89,trim89,←rect_eq,←rect_eq,pad_size89,Nat.add_sub_cancel_left]

def lower89 (x y z:ℕ):ℕ:=rectFast x y z-trim89 x y z
def upper89 (x y z:ℕ):ℕ:=
  (rectFast x y z+(if x+2≤y then simplexFast (y-x-2) else 0))-trim89 x y z

theorem tight_range89 (x y z:ℕ):
    lower89 x y z≤(tight89 x y z).card∧(tight89 x y z).card≤upper89 x y z:=by
  let R:=rectangle x y z
  let P:=pad89 (y-x) y z
  let A:=R.filter (fun q=>¬extent89 q≤x)
  let B:=P.filter (fun q=>q.2.2.1+q.2.1+q.1≤x+1+q.2.2.2)
  let C:=P.filter (fun q=>¬q.2.2.1+q.2.1+q.1≤x+1+q.2.2.2)
  have he:A.card=B.card:=by
    apply Finset.card_bij' (fun q _=>⟨q.1,q.2.1,q.2.2.1,extent89 q-x-1⟩)
       (fun q _=>⟨q.1,q.2.1,q.2.2.1,x+1+q.2.2.2-q.1-q.2.1-q.2.2.1⟩)
    · rintro ⟨d,c,b,a⟩ h
      obtain ⟨h,j⟩:=mem_filter.mp h
      simp only [R,rectangle_mem,extent89] at h j ⊢
      congr 3
      omega
    · rintro ⟨d,c,b,a⟩ h
      simp only [B,P,mem_filter,pad_mem89,extent89] at h ⊢
      congr 3
      omega
    · rintro ⟨d,c,b,a⟩ h
      obtain ⟨h,j⟩:=mem_filter.mp h
      apply mem_filter.mpr
      simp only [R,P,rectangle_mem,pad_mem89,extent89] at h j ⊢
      omega
    · rintro ⟨d,c,b,a⟩ h
      apply mem_filter.mpr
      simp only [R,B,P,mem_filter,rectangle_mem,pad_mem89,extent89] at h ⊢
      omega
  have hc:C.card≤(if x+2≤y then simplexFast (y-x-2) else 0):=by
    split
    · rw [← choose_eq,←simplex_card]
      apply Finset.card_le_card_of_injOn
        (fun q:Quad=>⟨q.1,q.2.1,q.2.2.2,q.2.2.1+q.2.1+q.1-x-2-q.2.2.2⟩)
      · rintro ⟨d,c,b,a⟩ h
        simp only [C,P,Finset.mem_coe,mem_filter,pad_mem89,simplex,mem_sigma,mem_range] at h ⊢
        omega
      · rintro ⟨d,c,b,a⟩ h ⟨d',c',b',a'⟩ h' eq
        simp only [C,P,Finset.mem_coe,mem_filter,pad_mem89] at h h'
        have ed:=congrArg (fun q:Quad=>q.1) eq
        have ec:=congrArg (fun q:Quad=>q.2.1) eq
        have ea:=congrArg (fun q:Quad=>q.2.2.1) eq
        have eb:=congrArg (fun q:Quad=>q.2.2.2) eq
        dsimp only at ed ec ea eb
        rw [ed,ec,ea]
        congr 3
        omega
    · suffices C=∅ by simp [this]
      ext ⟨d,c,b,a⟩
      simp only [C,P,mem_filter,pad_mem89,notMem_empty,iff_false]
      omega
  have hA:(tight89 x y z).card+A.card=R.card:=card_filter_add_card_filter_not ..
  have hB:B.card+C.card=P.card:=card_filter_add_card_filter_not ..
  rw [lower89,upper89,trim89_eq,←rect_eq]
  change R.card-P.card≤_∧_≤R.card+_-P.card
  omega
end
end Koala6979.Part41
