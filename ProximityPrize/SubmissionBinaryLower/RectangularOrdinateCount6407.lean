import ProximityPrize.SubmissionBinaryLower.RectangularOrdinate6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407RectangularOrdinateCount

open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates B6407RectangularOrdinate
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

private def block (w W d k r : ℕ) : Finset (ℕ×ℕ×ℕ×ℕ) :=
  let cost := k*(w-1)+r*w
  let rem := W-cost
  let hi := min (rem/(2*w)) ((d-r)/2)
  (Finset.range (hi+1)).biUnion fun b =>
    (Finset.range ((rem-2*b*w)/2+1)).image fun a => (k,r,b,a)

private def parity (w W s d k r : ℕ) : Finset (ℕ×ℕ×ℕ×ℕ) :=
  if k+r≤s ∧ k*(w-1)+r*w≤W ∧ r≤d then block w W d k r else ∅

def rectangle (w W s d : ℕ) : Finset (ℕ×ℕ×ℕ×ℕ) :=
  (Finset.range (s+1)).biUnion fun k => (Finset.range 2).biUnion fun r => parity w W s d k r

def parityCount (w W s d k r : ℕ) : ℕ :=
  if k+r≤s ∧ k*(w-1)+r*w≤W ∧ r≤d then
    let rem := W-(k*(w-1)+r*w)
    ∑ b∈Finset.range (min (rem/(2*w)) ((d-r)/2)+1),((rem-2*b*w)/2+1)
  else 0

def rectCount (w W s d : ℕ) : ℕ := ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,parityCount w W s d k r

private theorem mem_parity (w W s d k r : ℕ) (x : ℕ×ℕ×ℕ×ℕ) :
    x∈parity w W s d k r ↔
      (k+r≤s ∧ k*(w-1)+r*w≤W ∧ r≤d) ∧
      ∃ b<min ((W-(k*(w-1)+r*w))/(2*w)) ((d-r)/2)+1,
        ∃ a<(W-(k*(w-1)+r*w)-2*b*w)/2+1,(k,r,b,a)=x := by
  unfold parity
  split_ifs with h
  · simp only [h,true_and,block,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image]
  · simp [h]

theorem mem_rectangle_iff (w W s d k r b a : ℕ) (pos : 0<w) :
    (k,r,b,a)∈rectangle w W s d ↔ (k,r,b,a)∈kerDIdxFinset w W s ∧ 2*b+r≤d := by
  rw [mem_kerDIdxFinset_iff w W s pos]
  simp only [rectangle,Finset.mem_biUnion,Finset.mem_range,mem_parity,Prod.mk.injEq]
  constructor
  · rintro ⟨k',_,r',rr,⟨kr,wg,dr⟩,b',hb,a',ha,rfl,rfl,rfl,rfl⟩
    have bm := Nat.lt_succ_iff.mp hb
    have le₁ := bm.trans (min_le_left _ _)
    have le₂ := bm.trans (min_le_right _ _)
    have t₁ := (Nat.le_div_iff_mul_le (by omega : 0<2*w)).mp le₁
    have t₂ := (Nat.le_div_iff_mul_le (by decide : 0<2)).mp le₂
    have rem : 2*b'*w≤W-(k'*(w-1)+r'*w) := by
      rw [show 2*b'*w=b'*(2*w) by ring]
      exact t₁
    have z := (Nat.le_div_iff_mul_le (by decide : 0<2)).mp (Nat.lt_succ_iff.mp ha)
    exact ⟨⟨rr,kr,by omega⟩,by omega⟩
  · rintro ⟨⟨rr,kr,wg⟩,dr⟩
    refine ⟨k,by omega,r,rr,⟨kr,by omega,by omega⟩,b,?_,a,?_,rfl,rfl,rfl,rfl⟩
    · apply Nat.lt_succ_iff.mpr
      apply le_min
      · apply (Nat.le_div_iff_mul_le (by omega : 0<2*w)).mpr
        rw [show b*(2*w)=2*b*w by ring]
        omega
      · apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
        omega
    · apply Nat.lt_succ_iff.mpr
      apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
      omega

private theorem parity_card (w W s d k r : ℕ) :
    (parity w W s d k r).card=parityCount w W s d k r := by
  unfold parity parityCount
  split_ifs with h
  · unfold block
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro b _
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range _
      · intro x y eq
        exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj eq).2).2).2
    · intro b _ j _ neq
      apply Finset.disjoint_left.mpr
      intro x hx hxr
      obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hx
      obtain ⟨a',_,ha'⟩ := Finset.mem_image.mp hxr
      exact neq (congrArg (fun u : ℕ×ℕ×ℕ×ℕ => u.2.2.1) (ha.trans ha'.symm))
  · simp

theorem rect_card (w W s d : ℕ) : (rectangle w W s d).card=rectCount w W s d := by
  unfold rectangle rectCount
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl (fun r _ => parity_card w W s d k r)
    · intro r _ q _ ne
      apply Finset.disjoint_left.mpr
      intro x hr hq
      obtain ⟨_,b,_,a,_,eq⟩ := (mem_parity w W s d k r x).mp hr
      obtain ⟨_,b',_,a',_,eq'⟩ := (mem_parity w W s d k q x).mp hq
      exact ne (congrArg (fun u : ℕ×ℕ×ℕ×ℕ => u.2.1) (eq.trans eq'.symm))
  · intro k _ l _ ne
    apply Finset.disjoint_left.mpr
    intro x hk hl
    obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨q,_,hq⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨_,b,_,a,_,eq⟩ := (mem_parity w W s d k r x).mp hr
    obtain ⟨_,b',_,a',_,eq'⟩ := (mem_parity w W s d l q x).mp hq
    exact ne (congrArg Prod.fst (eq.trans eq'.symm))

theorem slot_card (w W s d : ℕ) (pos : 0<w) :
    Fintype.card (CappedSlots w W s 0 0 d)=rectCount w W s d := by
  classical
  let R := rectangle w W s d
  have mem (e : ℕ×ℕ×ℕ×ℕ) : e∈R ↔ e∈kerDIdxFinset w W s ∧ ordinate e≤d := by
    rcases e with ⟨k,r,b,a⟩
    exact mem_rectangle_iff w W s d k r b a pos
  let E : CappedSlots w W s 0 0 d ≃ (R : Type) :=
    { toFun := fun i => ⟨i.1.1.val,(mem _).mpr ⟨i.1.1.property,i.property⟩⟩
      invFun := fun i => ⟨⟨⟨i.val,((mem _).mp i.property).1⟩,⟨0,by simp [width]⟩⟩,
        ((mem _).mp i.property).2⟩
      left_inv := by
        rintro ⟨⟨i,b⟩,h⟩
        apply Subtype.ext
        dsimp only
        apply Sigma.ext
        · exact Subtype.ext rfl
        have hb : b.val<1 := by simpa only [width,zero_mul,Nat.sub_zero] using b.isLt
        have eq : b.val=0 := by omega
        apply (Fin.heq_ext_iff (by rfl)).mpr
        exact eq.symm
      right_inv := by intro i; exact Subtype.ext rfl }
  rw [Fintype.card_congr E,Fintype.card_coe,rect_card]

theorem rect_mono (w a b s d : ℕ) (pos : 0<w) (ab : a≤b) :
    rectCount w a s d≤rectCount w b s d := by
  rw [←rect_card,←rect_card]
  apply Finset.card_le_card
  rintro ⟨k,r,t,x⟩ h
  rw [mem_rectangle_iff _ _ _ _ _ _ _ _ pos,mem_kerDIdxFinset_iff _ _ _ pos] at h ⊢
  exact ⟨⟨h.1.1,h.1.2.1,h.1.2.2.trans ab⟩,h.2⟩

end ProximityPrize.SubmissionBinaryLower.B6407RectangularOrdinateCount
